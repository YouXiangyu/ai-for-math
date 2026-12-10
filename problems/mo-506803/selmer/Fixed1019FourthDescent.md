# Fourth-descent decisions at the single fixed coefficient 1019

There are two distinct new certificates of existence **at $n=1019$**, at the rational slopes
$$
                      k=-131/31,\qquad k=-185/184 .
$$
On each of these two curves the target is locally soluble and the ordinary two-Selmer dimension is five. The Cassels pairing has radical of dimension three, consisting of the two rational root images and the target. Therefore [Colliot-Thélène–Skorobogatov, Corollary 1.3(i)](https://arxiv.org/pdf/2612.02859#page=6) gives a rational point on each covering and rank one on each Jacobian. The usual reconstruction gives an integer point with nonzero last coordinate on $X_{1019}$. This is independent of the old dimension-three certificate on slope $-41/12$ in its choice of fibre and descent. It uses the same external low-corank BSD theorem. It does not exhibit coordinates of either new rational point.

The computation also proves that several other specific everywhere locally soluble coverings at the same coefficient have no rational point. Those exclusions follow directly from a nonzero Cassels pairing, with no BSD input. They apply only to the indicated fibres.

## 1. Two positive certificates

For $a/b$ use
$$
 U=a(a+b),\quad V=b(a-b),\quad H=a^2-2ab-b^2,\quad
 K=H+4b^2,\quad G=4a^2-H,\quad A=1019UK,\quad B=1019VG.
$$
The target after multiplying by the rational root image at $X=0$ is $\alpha=(-GK,HK)$ in the Kummer coordinates $(X,X+A)$. The two root images have independent valuation vectors at $1019$, so they can be split off with a normalized system of pairs whose $1019$ valuations are both even.

At $a/b=-131/31$ a normalized basis $F_1,F_2,F_3$, with $F_1=\alpha$, is
$$
 (-312093363,171263363),\quad (-3506667,171263363),\quad (5,60805).
$$
Here $A=375985117400,\ B=-226814200596$. At $-185/184$ a basis in the same convention is
$$
 (-13955310723,13954902977),\quad
 (-13955310723,203873),\quad (15743730,5),
$$
and $A=38433118595,\ B=-4735852528824$.

Here are all the places contributing the nontrivial Hilbert sign to each of the three displayed Cassels-pairing entries, with the specific choice of primitive tangents in the certificate. Their parities are independent of the choices.

| slope | $12$ | $13$ | $23$ |
|---|---|---|---|
| $-131/31$ | $83,14083$ | $2,14083$ | $5,12161,14083$ |
| $-185/184$ | $3,203873$ | $2,3,5,23$ | $2$ |

In both cases the normalized matrix is
$$
 \begin{pmatrix}0&0&0\\0&0&1\\0&1&0\end{pmatrix}.
$$
Thus $F_1$ spans the normalized radical. This verifies the exact hypothesis of the cited corollary after restoring the root images. The full two-Selmer excess is three, so the ordinary dimension bound alone would not give these positive conclusions.

## 2. Reproducible checks

The data in [new_1019_data.json](new_1019_data.json) include primitive slopes, local $X$ witnesses, square-class bases and rational points on three projected conics of each covering used as a first input to the pairing. PARI/GP's $qfsolve$ supplied candidate rational conic points. The verification itself does not use PARI/GP, the rank bounds printed by PARI, numerical approximations to the $L$-function or an assumed bound on the height of rational points.

Run the following from the research directory.
~~~text
python -B round3/global_route/verify_fixed_1019.py round3/global_route/new_1019_data.json
python -B round3/global_route/verify_fixed_1019.py
~~~
The second command reads [fixed_1019_data.json](fixed_1019_data.json), containing a separate set of six older candidate slopes. The verifier uses only the Python standard library and its two local helper modules. It recomputes $A,B$, the bad support, the local square tests at each witness, and all group orders. A full binary matrix over the signed global square classes then checks the dimension and every proposed basis row, including the local conditions at $1019$.

For the pairing, take a basis triple $c,d,e$ with $cde$ square. The projected conics whose omitted indices are $1,2,3$ have diagonal coefficient triples
$$
 (-(A-B),d,-e),\qquad(-B,-c,e),\qquad(-A,-c,d).
$$
The verifier checks the input rational point on each conic and computes a primitive tangent form. At a finite place it selects a rational $X$ at which $(X,X+A,X+B)$ lies in the required three square classes, permitting the zero coordinate above a root. Each needed square root of $(X+\mathrm{shift})/\mathrm{class}$ is taken in the local field. For certification, the odd unit root is lifted with exact modular arithmetic, the dyadic root is checked with three spare digits, and the projective coordinates are multiplied by a common power of the local prime. The working precision must exceed the valuation of every tangent form, with three sign digits retained at $2$. This checks the resulting Hilbert bits at genuine local points. At the real place the sign calculation uses rational enclosing intervals for real square roots. At the remaining odd good primes the reductions of the projected conics and tangent points are smooth and primitive, so the tangent evaluations have even valuation, as explained in [the reference calculation](FourthDescentFamily.md).

## 3. Other decisions and their scope

| slope | ordinary dimension | full radical dimension | target in radical | conclusion on this fibre |
|---|---:|---:|---|---|
| $-7/2$ | 4 | 4 | yes | undecided |
| $-49/24$ | 5 | 3 | no | no rational point |
| $-41/40$ | 5 | 3 | no | no rational point |
| $-41/12$ | 3 | 3 | yes | rational point by the cited corollary, as previously known |
| $-81/64$ | 5 | 3 | no | no rational point |
| $-121/32$ | 5 | 5 | yes | undecided |

Among eleven additional slopes with ordinary dimension five, the two in Section 1 give rational points. The other nine have a nontrivial target pairing and hence no rational point:
$$
 -139/14,\ -147/130,\ 153/28,\ 175/66,\ -207/14,\ -227/223,\ 231/74,\ -231/158,\ -249/176.
$$
These are checks of the listed slopes. There is no claim of exhaustiveness over all rational slopes, and no conclusion about a different fixed coefficient.

## 4. Supplementary fixed inputs

The same verifier can accept an explicitly named coefficient and pivot. Run
~~~text
python -B round3/global_route/verify_fixed_1019.py round3/global_route/four_requested_fibres.json
~~~
The target is the first normalized basis element in each case.

| fixed $n$ | slope | full Selmer dimension | normalized Cassels matrix | full radical dimension | decision on this fibre |
|---:|---|---:|---|---:|---|
| 1199 | $13/4$ | 5 | rows $011,100,100$ | 3 | no rational point |
| 1111 | $7/2$ | 4 | rows $01,10$ | 2 | no rational point |
| 1103 | $-27/7$ | 4 | rows $00,00$ | 4 | target in radical, undecided |
| 1157 | $-21/5$ | 4 | rows $01,10$ | 2 | no rational point |

For the first pairing entry involving the target, the nontrivial local contributions are respectively $\{2,11,113\},\{2,5,179\},\{2,3,11,19\},\{2\}$. The other target entry at $1199$ is nontrivial at $113$ alone. All candidate rational tangent points, local Kummer generators and the chosen normalization are included in the [supplemental data](four_requested_fibres.json). The three exclusions are direct Cassels-pairing obstructions, independent of the low-corank BSD theorem.
