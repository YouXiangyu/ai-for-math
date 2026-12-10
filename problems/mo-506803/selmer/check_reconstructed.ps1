param(
    [Parameter(Mandatory = $true)]
    [string] $LakeProject
)

$ErrorActionPreference = 'Stop'
$project = (Resolve-Path -LiteralPath $LakeProject).Path
$problem = Split-Path -Parent $PSScriptRoot
$repository = Split-Path -Parent (Split-Path -Parent $problem)
$eligibilityDir = Join-Path $problem 'counter'
$modules = Join-Path $repository '.lts-run\reconstructed-modules'
[void][System.IO.Directory]::CreateDirectory($modules)

$previousLeanPath = $env:LEAN_PATH
Push-Location -LiteralPath $project
try {
    $eligibility = Join-Path $eligibilityDir 'Eligibility.lean'
    $compiled = Join-Path $modules 'Eligibility.olean'
    & lake env lean -j 1 -R $eligibilityDir -o $compiled $eligibility
    if ($LASTEXITCODE -ne 0) {
        throw 'The prerequisite Eligibility.lean did not pass.'
    }
    $env:LEAN_PATH = if ([string]::IsNullOrEmpty($previousLeanPath)) {
        $modules
    } else {
        $modules + [System.IO.Path]::PathSeparator + $previousLeanPath
    }
    $source = Join-Path $PSScriptRoot 'Reconstructed.lean'
    & lake env lean -j 2 -R $PSScriptRoot -DautoImplicit=false -DrelaxedAutoImplicit=false $source
    if ($LASTEXITCODE -ne 0) {
        throw 'The reconstructed witness table did not pass.'
    }
} finally {
    $env:LEAN_PATH = $previousLeanPath
    Pop-Location
}
