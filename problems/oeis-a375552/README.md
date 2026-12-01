# A375552 · 排除任意有限范围的素数拼接候选

对素数输入 $p$，寻找素数 $q$，使把 $p+q$ 与 $q$ 按顺序十进制拼接所得的整数也是素数。相关数列记录最小的候选 $q$，并按首次出现的顺序列出新值。原题预期在适当补上 2、5 后，得到素数的一个排列。[OEIS A375552](https://oeis.org/A375552) · [伴随数列 A375553](https://oeis.org/A375553) · [站内题目](https://lefttosolve.com/p/oeis-a375552)

**已证的无条件结论。** 对任意两个界 $B,X$，都存在素数 $p>X$，使所有 $q\le B$ 中的素数候选同时失败。

记 $C(x,q)=10^{d(q)}x+q$，其中 $d(q)$ 是十进制位数。取所有不超过 $B$ 的素数 $q$，将 $C(1+q,q)$ 相乘得 $M$。选取大于 $\max(X,1)$ 且模 $M$ 余 1 的素数 $p$；模任意正整数余 1 的素数有无穷多个。于是 $C(1+q,q)$ 整除 $C(p+q,q)$。前者大于 1 且严格小于后者，给出了后者的真因子。若候选集为空，结论直接成立。[Mathlib 使用的素数存在定理](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/PrimesCongruentOne.lean)

因此，若每个输入素数都能找到某个候选，最小候选的取值必无界。其首次出现索引有无穷多个，这些位置的值互不相同。用 2 或 5 作为末尾的拼接数一定是合数，因此补到开头的 2 和 5 也不会与后续各项重复。这给出原题单射部分的条件证明。所有输入是否有解、所有素数是否都出现，仍待证明。

在 Lean 4.33.1、Mathlib v4.33.1 的 Lake 项目中运行 `lake env lean <本目录>/A375552PrimeConcatenations.lean`。定理 `forced_composites` 同时允许指定 $B$ 与 $X$。序列定义来自 @max-otc 的站内形式化。[完整 Lean 文件](A375552PrimeConcatenations.lean) · [上游定义](https://github.com/lefttosolve2/open-math-agents/blob/84d4e2c9f94e55f667dfeb9fff4cee2f653f993b/statements/oeis-a375552.lean) · [上游许可](../../third-party/left-to-solve/)

[返回项目目录](../../README.md)

强化版还形式化了另一个条件结论：只假定两条线性型的 Dickson 猜想，就可推出最小见证无界及数列的单射性。给定 $B$，将一个较大的新候选 $q$ 选在适当的剩余类，再同时使输入 $p$ 和它的目标拼接为素数。Lean 定理为 `unbounded_of_dickson` 和 `injective_of_dickson`。此外，对每个给定素数 $q\notin\{2,5\}$，可以分别为各个更小候选选取辅助素数，证明在同一猜想下 $q$ 本身会作为最小候选出现。最后这条强化在下列文字证明中给出，尚未完成 Lean 核验。[逐个指定候选的证明](PRESCRIBED.md)
