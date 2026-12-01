# OEIS A349576 · 相邻项的最大公因数与短周期

从 $a_1=1, a_2=5$ 出发，按 $a_{n+2}=(a_n+a_{n+1})/\gcd(a_n,a_{n+1})+1$ 生成序列。OEIS 猜想它没有最终周期。这里证明了两个部分结果。完整猜想仍然开放。[OEIS 原题](https://oeis.org/A349576) · [Left to Solve 题目](https://lefttosolve.com/p/oeis-a349576)

1. 任意给定起点，后面必然还能找到两个相邻且互素的项。
2. 即使允许任意长的前缀，从某处开始的周期也不可能是 1、2 或 3。

## 证明

所有项都是正奇数，从第二项起至少为 3。相邻项若为 $(3,3)$，其前一对也必须是 $(3,3)$，因为 $(x+3)/\gcd(x,3)=2$ 只能给出 $x=3$。初始对为 $(1,5)$，所以轨道不会到达 $(3,3)$。

假设某一尾段再也没有互素相邻项，则其中每对相邻项的最大公因数都是至少 3 的奇数。在该尾段中，选取一对，使两项较大值 $B$ 尽可能小。由上一段知 $B>3$。接下来生成的两项都不大于 $2B/3+1<B$，与 $B$ 的最小性矛盾。这证明了第一条。

若有最终周期，可在周期内选互素相邻项 $x,y$。下一项 $z=x+y+1$ 比前两项都大，排除了周期 1 和 2。若周期为 3，令 $d=\gcd(z,y)$、$e=\gcd(x,z)$，则

$$
(x-1)d=x+2y+1,\qquad (y-1)e=2x+y+1.
$$

两个公因数都不可能为 1，因此均至少为 3。它们也不能同时为 3，因为两式会同时要求 $x=y+2$ 和 $y=x+2$。至少有一个公因数达到 5。把这些下界代回两式得到 $x,y\le 7$。两项都是至少 3 的奇数，只剩 $\{3,5,7\}^2$ 中的九对，逐对代回均不能产生所需的三步循环。

## Lean 核验

[Progress.lean](Progress.lean) 导入平台的原始定义。文末打印两个定理的公理依赖。使用 Lean 4.33.1 与 Mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`。上游题面来自提交 `bf5a36814ac3883731406b7bc761d2b2a4d24744`。[固定版本的题面](https://github.com/lefttosolve2/open-math-agents/blob/bf5a36814ac3883731406b7bc761d2b2a4d24744/statements/oeis-a349576.lean)

在本目录运行下列命令，指定已准备好 Mathlib 缓存的 formal-conjectures 项目以及上游题面。程序先校验题面 SHA-256，再编译题面和证明，并自动清理本次核验的临时目录。若指定版本的 Lean 不在 PATH，可追加 `--lean` 和可执行文件路径。

```text
python verify.py --fc /path/to/formal-conjectures --statement /path/to/open-math-agents/statements/oeis-a349576.lean
```

官方题面保留了开放猜想的 `sorry`。这两个部分定理仅使用题面的序列定义。在固定版本题面上，两个定理均已通过 Lean 内核检查。两次公理审计的输出相同，均为 `[propext, Classical.choice, Quot.sound]`。
