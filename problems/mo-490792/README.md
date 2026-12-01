# MathOverflow 490792：两个剩余同余类中的最小素因子

设 $F(n)=n^6+6^n$。对于每个 $r\in\{7,35\}$ 和每个自然数 $B$，存在正整数 $a,d$，使所有 $k\geq 0$ 都满足

$$
a+dk\equiv r\pmod{42},\qquad \operatorname{minFac}(F(a+dk))>B.
$$

因此，在每个剩余同余类里，任意有限素数集合都漏掉了一整条等差数列。这条数列在自然数中的密度是 $1/d$，其中 $d$ 可以随 $B$ 增长。Lean 定理直接给出整条等差数列及其正公差。密度是等差数列计数的直接推论。

## 证明

令 $W=\prod_{j=0}^{B}(6j+1)(6j+5)^2$。每项模 $6$ 都等于 $1$，所以 $W\equiv1\pmod6$。任一满足 $3<p\le B$ 的素数形如 $6j+1$ 或 $6j+5$，从而 $p\mid W$。取

$$
n=rW(6k+1),\qquad a=rW,\qquad d=6rW.
$$

由于 $7\mid r$ 且 $W(6k+1)\equiv1\pmod6$，有 $n\equiv r\pmod{42}$。若 $3<p\le B$，则 $F(n)\equiv6^n\not\equiv0\pmod p$。对于素数 $2,3$，则由 $\gcd(n,6)=1$ 得 $F(n)\equiv n^6\not\equiv0\pmod p$。又因 $n\ge7$，有 $F(n)>1$。它的最小素因子必大于 $B$。

## 与原题的关系

原题问是否所有 $n>1$ 都使 $F(n)$ 为合数。Dave Benson 在原讨论指出，素数值只能出现在 $n\equiv\pm7\pmod{42}$。Matthew Bolan、joro 等人讨论了有限模数覆盖的可能性。Left to Solve 已合入的归约也指出有限素数集不足以覆盖。这里给出两类各自的显式等差数列及 Lean 证明。主猜想与站点子题 `mo-490792.R1.H1` 仍未解决，数学首创性未经确认。[MathOverflow 原讨论](https://mathoverflow.net/questions/490792/is-n66n-composite-for-all-n1) · [上游归约及作者](https://github.com/lefttosolve2/open-math-agents/pull/98019) · [站点子题](https://lefttosolve.com/api/problems/mo-490792.R1.H1)

另一个可复核的结论是，对应的二元多项式在有理数上不可约，且没有能整除其全部整数取值的固定素数。[证明及 Lean 代码说明](POLYNOMIAL.md)

## 本地复算

固定环境为 Lean `4.33.1`、formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`、Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。若已有该版本且建好了 Mathlib，在 formal-conjectures 项目根目录执行以下命令，将路径替换为本文件夹的绝对路径。

```powershell
lake env lean 'D:\path\to\mo-490792\PrimeAvoidance.lean'
```

源码中的 `progression` 证明整条等差数列结论，`large_minFac` 还允许预先指定指标下界。末尾两条 `#print axioms` 输出各定理使用的公理。检查结果见 [verification.txt](verification.txt)。

## 上游提交

在指标模 42 余 7 的分支，直接排除模 5 的两类指标及一类完全幂指标。归约已通过平台检查器的本地核验，PR 页面记录上游的审查和合并状态。[Lean 归约](mo-490792.R1.H1.R1.lean) · [Left to Solve PR #172799](https://github.com/lefttosolve2/open-math-agents/pull/172799)
