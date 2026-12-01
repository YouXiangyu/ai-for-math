# Erdős #366 · 相邻的两个 3-full 数

若一个正整数的每个质因子的指数都至少为 3，则称其为 3-full。问题的这个变体问是否存在两个连续的 3-full 数。脚本在 $1\le n\le10^{15}$ 中穷举所有可能的起点，找到 **0 对**。这是有界复核。Erdős Problems 的文献记录中还有更大范围的相关计算。[问题来源](https://www.erdosproblems.com/366) · [站内变体](https://lefttosolve.com/p/Erdos366.erdos_366.variants.weaker)

在本目录运行 `python check_cube_full.py`。为覆盖起点恰等于上界的情形，候选生成到 $10^{15}+1$。

任一 3-full 数唯一写成 $a^3b^4c^5$，其中 $b,c$ 无平方因子且互质。逐个看质因子的指数，按模 3 的余数选择拿出 0、4 或 5 次，把剩余的 3 的倍数归入 $a^3$。这给出完备枚举，且允许 $a$ 与 $b,c$ 共享质因子。数字 1 也计入。

| 枚举上界（含端点） | 3-full 数个数 | 最小间距 |
| --- | ---: | ---: |
| 100,001 | 129 | 3 |
| 1,000,000,000,000,001 | 434,572 | 3 |

最小间距由 $125=5^3$ 和 $128=2^7$ 达到。对第一个范围还逐个试除分解，并断言两种方法给出的有序列表完全相同。

站内 R1.H1 声称在 10 万以内存在一个这样的起点，本次计算排除了该有限分支。上游已在另一份归约的 `no_small_pair` 引理中用 Lean 证明了同一排除结论。[R1.H1 定义](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos366.erdos_366.variants.weaker.R1.lean) · [已合入的 PR #4100](https://github.com/lefttosolve2/open-math-agents/pull/4100)

[返回项目目录](../../README.md)
