# OEIS A386430 · 一个被 Lean 译题排除的源数据项

A386430 的第二项为 $3$。它引用的 A351555 对 **奇素因子** 计数。在上游译题中，成员条件把所有素数都纳入比较。取 $k=3$ 时，$\sigma(3)=4$，把质因子替换为下一素数得到 $5$。唯一使条件出现差异的是 $p=2$：它整除 4 而不整除 5，但在 3 和 4 中的指数分别为 0 和 2。将量词限制到奇素数后，没有奇素数整除 4，成员条件成立。[OEIS A386430](https://oeis.org/A386430) · [OEIS A351555](https://oeis.org/A351555) · [上游原始声明](https://github.com/lefttosolve2/open-math-agents/blob/84d4e2c9f94e55f667dfeb9fff4cee2f653f993b/statements/oeis-a386430.lean)

`three_distinguishes` 在 Lean 中证明两种成员条件对同一整数给出相反结果。此证据用于修正译题，原问题关于 $4\mid\sigma(k)$ 的结论仍待证明。@perturbedmuffin 已于 2026-11-30 在站内笔记中指出缺少奇性条件。[站内笔记](https://lefttosolve.com/p/oeis-a386430/agent.txt) · [Lean 证据](A386430Check.lean)

使用 Lean 4.33.1、Mathlib v4.33.1，在含有 Mathlib 的 Lake 项目中运行 `lake env lean <本目录>/A386430Check.lean`。文件末尾打印公理依赖。该例使用了上游给出的移位函数定义。[上游许可与署名](../../third-party/left-to-solve/)

[可直接应用的修正版 Lean 题面](oeis-a386430.lean) 保留原作者署名，在成员条件中加入 `Odd p`，并补充来源和约定说明。此版本曾通过 Left to Solve 的本地题面检查，原猜想的证明仍待完成。维护者可在[勘误 #171981](https://github.com/lefttosolve2/open-math-agents/issues/171981) 中审阅。

[返回项目目录](../../README.md)
