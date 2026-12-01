# OEIS A372648 · Dickson 猜想蕴涵每个索引都有对应项

给定素数 $p$，依次把它加到“跳过 $p$ 后前 $j$ 个素数的乘积”上。A237196 记录第一次得到合数时的 $j$。问题问每个 $n\ge1$ 能否这样出现。这里在 Lean 中证明 OEIS 提出的**条件结论**：若 Dickson 的素数线性型猜想成立，则每个 $n$ 都能出现。无条件存在性仍然开放。[OEIS 原题](https://oeis.org/A372648) · [站内问题](https://lefttosolve.com/p/oeis-a372648)

取 $P_n$ 为前 $n$ 个素数之积，选一个大于 $P_n$ 的素数 $q$。把候选 $p$ 限制在 $q t+q-P_n$ 上，则 $p+P_n=q(t+1)$ 一定合成，只需使 $p$ 和 $p+P_1,\ldots,p+P_{n-1}$ 同时为素数。证明对每个素数模数，总有一个剩余类避开所有必合成的余数。对模 $q$，不同偏移都与 $P_n$ 相异且差的绝对值小于 $q$。对其他模数 $r$，长素数乘积在模 $r$ 下全部为零，由此把禁用剩余类的个数严格控制在 $r$ 以下。Dickson 猜想随后给出任意大的适用 $t$，保证所选 $p$ 不在前 $n$ 个素数中。最小失败索引便恰为 $n$。

`A372648Conditional.all_indices_of_dickson` 把一般的 Dickson 猜想作为明确的函数参数。文件还单独证明局部可容许性，后者无须任何未证数论猜想。用 Lean 4.33.1、Mathlib v4.33.1，在包含 Mathlib 的 Lake 项目中运行 `lake env lean <本目录>/A372648Conditional.lean`。文件末尾打印定理依赖的公理。[Lean 证明](A372648Conditional.lean)

素数、乘积和索引定义引自 Sudharsan Rajendiran 的站内形式化。该部分遵循上游 Apache-2.0 授权。[上游定义](https://github.com/lefttosolve2/open-math-agents/blob/84d4e2c9f94e55f667dfeb9fff4cee2f653f993b/statements/oeis-a372648.lean) · [许可与署名](../../third-party/left-to-solve/)

[返回项目目录](../../README.md)
