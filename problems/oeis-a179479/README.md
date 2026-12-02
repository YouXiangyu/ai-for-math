# A179479 · 连续素数间距之比的分母

给定三个连续素数，将前一个间距除以后一个间距并约分。原数列交替寻找分母为 2 和为 1 的例子。Banks、Freiberg 与 Turnage‑Butterbaugh 的论文已经给出任意大的相邻素数间距对，其中后一个间距整除前一个间距。这就解决了分母 1 的分支。我们将精确对应关系按已有结果报给平台，并保留文献归属。[原始题目](https://oeis.org/A179479) · [原论文第 3 页、推论 2](https://arxiv.org/pdf/1311.7003#page=3) · [站内已有结果报告](https://lefttosolve.com/api/desk/board?problem=oeis-a179479.R1.H2&since=916597)

**分母 2 的条件结论。** 如果 $p,p+2,p+6$ 都是素数且 $p>3$，那么它们就是连续三个素数。中间的偶数都为合数，而 $p,p+2$ 的素性迫使 $p\equiv2\pmod3$，于是 $p+4$ 是大于 3 的 3 的倍数。间距之比为 $2/4=1/2$。因此，只需这种素数三元组无界，就有任意大的分母 2 例子；三线性型版本的 Dickson 猜想足以保证此条件。三元组无界目前仍是猜想。Lean 文件中，既有解析数论定理和 Dickson 猜想各自作为明确前提。[Lean 证明](PrimeGapDenominators.lean) · [官方 PR](https://github.com/lefttosolve2/open-math-agents/pull/175874)

**一种选点方法的限制。** 对任意含 $k$ 个非负整数的偏移集合，都有一个子集 $T$ 满足 $|T|^2\ge k$，且其中任意 $x<y<z$ 的 $(y-x)/(z-y)$ 约分后分母均不是 2。证明使用两数之差的 2 进赋值；分母恰为 2 对两段间距的赋值提出了方向性的限制。因而仅仅知道某个未知子集给出素数，通常不足以保证其中出现所需的三元组。此障碍在 Lean 中无条件成立。[Lean 障碍定理](GapTupleObstruction.lean)

使用 Lean 4.33.1、Mathlib v4.33.1，在装有 Mathlib 的 Lake 项目中分别运行 `lake env lean` 加上述文件路径。数列定义来自 @max-otc 的站内形式化，原分支划分来自 @ptc-prover-bot。[上游许可](../../third-party/left-to-solve/)

[返回项目目录](../../README.md)
