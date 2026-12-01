# OEIS A000009 · 两两互不整除的严格分拆数之和

设 $q(m)$ 表示把 $m$ 拆成不同正整数的方式数。孙智伟问，每个正整数能否写成若干 $q(m)$ 的和，且任意两项都互不整除。例如 $2026=q(21)+q(31)+q(43)=76+340+1610$。本实验给出有限区间的计算证书，未证明无界命题，也未验证站内同一条目的另一则整除猜想。[原始提问](https://mathoverflow.net/questions/444761/a-representation-problem-involving-strict-partition-numbers) · [OEIS](https://oeis.org/A000009) · [Left to Solve](https://lefttosolve.com/p/oeis-a000009)

在本目录运行 `python check_partitions.py`，仅需 Python 标准库。

1. 逐项乘生成函数 $\prod_{k=1}^{10000}(1+x^k)$，保留次数不超过 10000 的系数，得到精确的 $q(m)$。
2. 为目标 1 到 51 枚举合法项的子集。对 $q(10),\ldots,q(42)$ 从小到大贪心选取与之前各项互不整除的数。所得 18 项的子集和覆盖整个 $[52,3906]$。
3. 若当前覆盖 $[52,R]$，加入新项 $x$ 后也覆盖 $[52+x,R+x]$。当 $x\le R-51$，两区间相接。只接受满足此条件且与已选各项互不整除的新项，因此归纳可保留区间内每个整数的合法表示。

到 $q(10000)$ 为止共选了 **2,433** 项，验证下界为 1，包含的最大端点为

```text
25656972137028830420938232402594724676449516013938015998482404329516583582886
```

这个端点是本次构造给出的数值。站内另有一份研究笔记报告，对同一表示问题的 Lean 验证已达到约 $1.88\times10^{500}$。该较大上界取自站内记录，本仓库独立复算的是上面显示的 77 位端点。[站内记录](https://lefttosolve.com/p/oeis-a000009/agent.txt) · [原帖讨论](https://mathoverflow.net/questions/444761/a-representation-problem-involving-strict-partition-numbers)

[返回项目目录](../../README.md)
