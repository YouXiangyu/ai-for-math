# MO 506803 · 三个四次方与一个平方

[原始问题](https://mathoverflow.net/questions/506803) · [Left to Solve 主问题](https://lefttosolve.com/p/mo-506803) · [尚待证明的 H3](https://lefttosolve.com/p/mo-506803.R1.H3)

给定平方自由、与 $290=2\cdot5\cdot29$ 互素的正整数 $n$，能否总找到整数 $A,B,C,D$ 满足

$$D\ne0,\qquad A^4+B^4+C^4=2n^2D^4\ ?$$

**全称命题仍开放。** [上游归约](https://github.com/lefttosolve2/open-math-agents/blob/02034b35b5b8be1d24defc2f79c829e51d471314/reductions/mo-506803.R1.lean)的 H3 只留下 $n>1000$ 且不能写成 $3p^2+q^2$ 的情形。这里给出了该范围内的无穷解族及可逆的二次方程组，证明了本原解的同余限制，另有两个方向的计数结果。

一个可以手算核对的例子是 $n=1193$。它是素数，模 $3$ 余 $2$，而 $3p^2+q^2$ 模 $3$ 只能余 $0$ 或 $1$。取 $D=1$ 得

$$1^4+12^4+41^4=2\,846\,498=2\cdot1193^2.$$

[阅读英文 PDF 审阅稿，共 36 页](density/output/pdf/MO-506803-density-review.pdf)。主论证见第 2 至 7 页，后续章节给出局部计算、筛法和计数所用的引理。

## 全称命题与渐近结论

[定点条件证明](conditional/README.md)将每个合格参数的存在性归结到六个多项式同时取素值。Schinzel 假设 H 足够，尚未去掉这一猜想。[密度为 1 的证明稿](density/README.md)从另一方向研究全部合格参数，允许存在密度为零的例外。这两份推导都引用了近期的低余秩定理，未在 Lean 中完整形式化。

[第一条圆锥的精确判据和平方类构造](descent/Algebra.md)附三份 Lean 文件。[两项范数的局部研究](descent/TwoNorms.md)解释了哪些地方条件可以同步保证。[Left to Solve 的第二份归约](https://github.com/lefttosolve2/open-math-agents/pull/239563)只证明从两条明确假设可推出 H3。

## 固定参数的检验界

[加权筛法](density/MarkedSieve.md)给出两种不同的保证。对每个合格的 $n>1$，可以选斜率使额外需要核对至多 18 个素数，同时 Selmer 维数至多 21。换用[另一种斜率](density/NegativeQuartics.md)，可把实际失败素数的个数限制在 6 以内。两种构造仍然允许局部失败，也未保证维数降到 3。[固定系数与素数乘子](density/PrimeMultiplier.md)给出密度证明的另一项推论。

## 二下降的新进展

见[覆盖方程、有限证书和素数密度下界](selmer/README.md)。在引用低 Selmer 余秩预印本的前提下，区间 $1001\le n\le100000$ 的 21094 个 H3 参数均有逐例存在性证书，依赖同一低余秩定理。在此前单独做坐标搜索的 $1001\le n\le1200$ 区间，38 个参数已有 26 个列出具体坐标。对模 3 余 2 的素数，所证相对下密度超过 99.9697%。此比例不包括合数。另有[任意奇数个素因子的矩阵判据](selmer/composite.md)。全称问题仍未解决。

## 证明了什么

| 结果 | 证据和范围 |
| --- | --- |
| 构造出无穷多个 H3 中的解，且可让 $n$ 的每个素因子都超过任意预设的界。 | [Conic.lean](construct/Conic.lean) 的 `unbounded`。 |
| 将原式可逆地改写为两条二次方程，并给出一个双参数恒等式。 | [IntegralPencil.lean](IntegralPencil.lean) 的 `pencil_iff`、`family_proof`、`main`。最后一个定理显式保留了尚未证明的假设。 |
| 若 $n$ 为奇数且平方自由，任何本原解都有 $D$ 为奇数，$A,B,C$ 恰有一个偶数。把它记作 $C$，则 $C\equiv n-1\pmod4$。 | [Parity.lean](Parity.lean) 的 `primitive_quartic`，对非负整数坐标证明。整数坐标可取绝对值，偶数的正负不改变其模 4 的值。 |
| 在任意有限组允许的局部平方类中，仍有至少 $c\sqrt X$ 个不同的 H3 参数 $n\le X$ 可以取 $D=1$，对所有充分大的 $X$ 成立。 | [中文证明](construct/LocalClasses.md)和[计数推导](construct/Density.md)。使用 Weil 界、[Stewart–Top 定理 1](https://www.math.rug.nl/~top/StewartTop.pdf#page=8)和 [151 个小素数的精确检查](construct/verify_local.py)。常数可依赖指定的局部条件。 |
| 每个合格的 $n$ 都有处处局部点，且完整的 Brauer–Manin 集非空。 | [几何证明稿](geometry/brauer-manin.md)和 [Picard 群矩阵复算](geometry/verify_picard.py)。仍缺从这些局部条件推出有理点的一步。 |
| 任意预先固定的有限条曲线只能覆盖密度为零的平方自由参数。 | [固定曲线与代数斜率的限制](geometry/finite-curves.md)。也讨论了射影次数有统一上界的有理曲线。结论不限制整个双参数支配族。 |

后三行是数学证明稿，其中部分恒等式和有限计算有独立检查。它们未在 Lean 中完整形式化，也没有用作 Left to Solve 证明的公理。

## 第三轮的证明稿

给定正的非平方系数 $n$，只要 $X_n$ 已有一个有理点，就能通过有限次有理平方检验找到一条正秩纤维。原曲面上的有理点由此 Zariski 稠密，并具有 Hilbert 性质。收缩不等式已用 Lean 核验，终止性使用 Faltings 定理。这个结果的输入需要一组该系数的解。[正秩与算法](geometry/PositiveRank.md) · [稠密性证明](geometry/DensityFromPoint.md) · [收缩核验](geometry/Contraction.lean)

对于每个合格的 $n$ 和任意有限组指定地方，可以选到无穷多条斜率，覆盖在这些地方和 $H$ 以外的全部地方均可解，至多四个不同素数处可能失败。证明稿使用两次圆锥束构造和加权筛。四处仍可能失败，估计也没有给出这些纤维的 Selmer 维数。在这条参数族上，两条圆锥各自的互反律还说明，若唯一未定素数在 $H$ 中的指数为奇数，它也能通过。对每个给定 $n$，一个不可约八次多项式取足够大的素数值，就足以得到处处局部可解的纤维。[统一四处界](descent/UniversalFour.md) · [奇数指数与八次多项式](conditional/OneOctic.md) · [同一批斜率上的绝对 Selmer 维数上界](selmer/JointFourBound.md)

给定合格 $c$ 和任一指定二次数域，有无穷多个有解的平方自由倍数 $n=ch$，其中 $h$ 的所有素因子在该域分裂，也可全部大于任给的界。结论保留了乘子 $h$。[分裂乘子构造](construct/ChosenQuadraticField.md)

对于 $n=1177p$，一组可以逐个素数检验的同余和平方剩余条件保证 $X_n$ 有有理点。满足判据的 $p$ 在全体素数中的密度为 $1/512$。证明使用 Cassels 配对、Smith 的扭曲公式以及近期低余秩定理。整段证明仍是研究稿。脚本复算有限 Selmer 群和基准配对。[证明和判据](selmer/FourthDescentFamily.md) · [复算脚本](selmer/verify_fourth_slope.py)

对 $n=c(t^2+3)$，若 $c$ 是正有理数，原方程在 $\mathbf Q(t)$ 上有点当且仅当 $c=u^2+3v^2$ 对某对有理数 $u,v$ 成立。其余 $c$ 的通用曲面指数为 2。这个结论讨论参数公式，特定整数值仍可有解。另有一条判据刻画何时能在实数子域上用支配有理映射连接两个系数曲面。[参数公式与指数](geometry/ScaledEisenstein.md) · [不同系数之间的映射](geometry/DifferentCoefficients.md)

在一个有理圆锥参数族中，即使三项都是局部范数，原来的两条二次方程仍可能在同一处失败。$n=1019$ 和素数 $67$ 给出可手算的例子，有限域上的矛盾已由 Lean 核验。[范数计算](descent/EvenNorms.md) · [Lean 核验](descent/EvenNorms.lean)

本轮还整理了 821 个不同参数的明确整数见证。加上先前的搜索、公开表和正文算例，$1001\le n\le100000$ 区间内去重后共有 **844 个**合格参数具备明确坐标。所有标为存在性证书的参数仍按各自的证据计算。[见证表与复算说明](selmer/README.md)

## 后续的固定系数与系数族

对每个合格 $n$，商曲面 $x^4+y^4+Z^2=2n^2D^4$ 都有 Zariski 稠密的有理点。可使 $Z=hC^2$，其中平方自由 $h$ 的新素因子至多三个，均可超过任给的界。原题要求 $h=1$。[固定系数商曲面](geometry/FixedCoefficientQuotient.md) · [筛法细节](construct/FiveSplitPrimes.md)

在固定斜率 $39/14$，对文中指定素数类的任意多个素数之积，一个由互相 Legendre 符号定义的矩阵给出精确的二阶 Selmer 维数。行列式条件成立时可推出原曲面有点。另有无需互符号条件的三素数族，以及从 $n=1019$ 得到的可逐个检验的素数族。[任意长度的乘积](selmer/AllSubsetProducts.md) · [三个素数的同类乘积](selmer/SameClassProducts.md) · [从 1019 得到的素数族](selmer/PrimeClassFrom1019.md)

对于 $n=1019$，四下降还把一些处处局部有点的纤维严格判为没有有理点，另有两条二阶 Selmer 维数为 5 的纤维可推出有理点。一个固定斜率失败只排除这条纤维。[逐纤维证书](selmer/Fixed1019FourthDescent.md) · [为何所需斜率高度可以无界](geometry/HeightObstruction.md)

## 构造和缺口

取整数 $m,t$，令

$$
\begin{aligned}
F(m,t)&=3m^4+32m^2t^2+108t^4,\\
A&=m^2+2mt-6t^2,\qquad B=m^2-2mt-6t^2,\\
C&=2(m^2+6t^2).
\end{aligned}
$$

展开即得 $A^4+B^4+C^4=2F(m,t)^2$。只要 $F(m,t)=nD^2$ 且 $D\ne0$，就得到所求的解。例如 $m=1,t=4$ 给出 $F=28163$ 和 $(A,B,C,D)=(-87,-103,194,1)$。

固定 $m=1$。令 $t$ 为 $290$ 以及预设界内除 3 以外所有素数的公倍数，同时 $3\nmid t$。此时 $F$ 模 3 余 2，对其他指定小素数都模该素数余 3。因此 $F$ 的平方自由部分必大于预设界，且模 3 仍余 2。更广的构造见[双参数族](construct/LocalClasses.md)和[英文稿](construct/output/pdf/LocalClasses.pdf)。

对任意合格的 $R$ 和预设界 $M$，更广的构造可以给出无穷多个有解的 $n=Rh$，让 $h>1$ 的全部素因子都超过 $M$。**每次增大 $M$，得到的 $h$ 也可能变大。** 由此推不出 $h=1$。要证明任意给定的 $R$ 都有解，仍需控制所有未指定素数处的赋值，或直接为剩余的 $R$ 构造两条二次方程的公共点。

## 二次方程中的符号

记 $h=r^2-2s^2,\ a=-r^2+4rs-2s^2,\ b=r^2-2rs+2s^2$，并令 $S=x^2+z^2$。经过必要的坐标交换，只要 $n>0$，原问题的整数解存在性就等价于存在整数 $r,s,x,y,z,d$ 使 $hd\ne0$ 且

$$hy^2=aS-2bxz,\qquad hnd^2=bS-axz.$$

[原文第 2 页的辅助方程](https://www.kaynet.or.jp/~kay/misc/paper/math-paper-de.pdf#page=2)值得注意。按式 (4) 的符号约定，式 (5) 的混合项应取负号。代入 $u=3/2,\ x=9,\ y=22,\ z=d=1$，印出的加号给出

$$22^2=7(9^2+1)-10\cdot9,\qquad 473=5(9^2+1)+7\cdot9.$$

但 $9^4+22^4+1=240818=2\cdot347^2\ne2\cdot473^2$。这个例子只否定印出的辅助推论，不能据此断定 $n=473$ 无解。`printed_sign` 逐式检查了这些等式。

## 有限范围内的整数见证

[第一轮](counter/README.txt)与[第二轮](counter2/README.txt)去重后合计 **27** 个参数，其中 8 个来自 [Nakao 公开表](https://www.kaynet.or.jp/~kay/misc/de46-to1000.html)，19 个由本次搜索得到。这里不主张首次发现。正文另举的 $28163$ 和几何稿的 $23437$ 不计入两轮统计。

$1001\le n\le1200$ 内共有 **38** 个参数满足 H3 的全部前提。两轮搜索及公开表覆盖其中 **23** 个，另有 4 个公开表参数位于区间外。第三轮在斜率 $-21/16$ 和 $-29/21$ 上分别求出了 $n=1151,1077$ 的整数坐标，随后在斜率 $3$ 上用相对四下降求出了 $n=1187$ 的坐标，区间内增至 **26** 个。[重建与独立解析证明](selmer/Analytic1187.md)。另在 $n=154187$ 得到 $(2781,821,6002,13)$。这四例的题设和等式均已由 [Lean 内核核验](selmer/ExplicitPoints.lean)。以下 12 个已有存在性证书，仍缺显式整数坐标。

`1019, 1037, 1067, 1097, 1103, 1109, 1111, 1139, 1157, 1167, 1181, 1199`

搜索有高度限制。未命中不能排除更大的解。第二轮中 SymPy 返回过一个不满足所求方程的点，断言将其拦截。[异常记录](counter2/README.txt)给出了独立的正规化和回代步骤。所有保留见证都直接检验原始整数等式和 H3 前提。

## 复核

在本目录运行以下只读命令。第一、二条只用 Python 3.9+ 标准库，第三条另需 SymPy。

```sh
python -B verify_all.py
python -B construct/verify_local.py
python -B geometry/verify_picard.py
```

首轮六份 Lean 文件和 [Cover.lean](selmer/Cover.lean) 可在装有 Mathlib 的 Lean 4.33.1 项目中分别检查。这里使用的 [formal-conjectures 固定版本](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)与站点一致。在该项目根目录运行 `lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false <文件的绝对路径>`。除上表中的三份外，还有 [H3 筛选证明](counter/Eligibility.lean)、[首轮见证](counter/Witnesses.lean)和[次轮见证](counter2/Reverse.lean)。搜索脚本和重建脚本会生成文件，建议在副本中运行。

[返回成果集](../../README.md)
