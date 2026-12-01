# OEIS A351458 · 多完全数的素数倍数与素数幂倍数

设 $\sigma(m)$ 为正约数之和，$F(m)$ 为 A276086 的素数进位制指数函数。若 $m\mid\sigma(m)$，记 $r=\sigma(m)/m$。原题问，$m\gcd(\sigma(m),F(m))=\sigma(m)\gcd(m,F(m))$ 与 $\sigma(m)\mid\sigma(\sigma(m))$ 是否总是等价。[OEIS 原题](https://oeis.org/A351458) · [Left to Solve 题目](https://lefttosolve.com/p/oeis-a351458)

**当 $r=p$ 是素数，且小于 $p$ 的每个素数都整除 $m$ 时，两个条件等价，而且它们都等价于 $p\nmid m$。** 这覆盖所有完全数（$p=2$）和所有偶三完全数（$p=3$）。OEIS 条目已说明，一类不被 3 整除的偶三完全数满足第一个条件。这里同时处理被 3 整除的情形，并把判定推广到一般素数指标。

## 为什么只需看少数素因子

若 $p$ 为任意素数，$m>0$，令 $a=v_p(m)$。对任意 $b\ge 0$，有

$$
\sigma(m)\mid\sigma(p^b m)\quad\Longleftrightarrow\quad a+1\mid b.
$$

写成 $m=p^a u$，其中 $p\nmid u$。约数和的积性使两边的 $\sigma(u)$ 抵消。剩下的是几何和 $1+p+\cdots+p^a$ 与 $1+p+\cdots+p^{a+b}$ 的整除关系。同时乘上 $p-1$ 后，由 $p^s-1\mid p^t-1\iff s\mid t$ 得到上式。取 $b=1$ 即得 $p\nmid m$。

将 $m$ 按基数 $2,3,5,\ldots$ 逐位相除，所得余数作为对应素数在 $F(m)$ 中的指数。若小于 $p$ 的所有素数之积 $P$ 整除 $m$，则 $p$ 对应的数字是 $(m/P)\bmod p$。因 $p$ 与 $P$ 互素，$p\mid F(m)$ 恰在 $p\nmid m$ 时成立。这给出素数指标定理。

更一般地，若 $r=p^b$、$b>0$，且所有不超过 $p$ 的素数都整除 $m$，则原题的等价式成立，当且仅当 $a+1\nmid b$。例如，当 $4\mid m$ 且 $\sigma(m)=4m$ 时，两条件都为假。这个判定不要求先枚举多完全数。

## 约化后还需证明什么

在第一个条件中，令 $g=\gcd(m,F(m))$，它恰好等价于 $r\mid F(m)/g$。当 $r$ 有至少两个不同的素因子时，第二个条件也能局部计算：将 $\sigma(m)$ 和 $\sigma(rm)$ 分解为每个素数贡献的几何和，再抵消所有不整除 $r$ 的素数所贡献的因子。约化文件提出两个互不重叠的剩余命题。

- **H1** 处理尚未覆盖的素数幂指标 $r=p^b$。当所有不超过 $p$ 的素数都整除 $m$ 时，只需排除 $v_p(m)+1\mid b$。在其余情形，要证明 $p^b\mid F(m)/g$ 和 $v_p(m)+1\mid b$ 等价。
- **H2** 处理有至少两个不同素因子的指标，只比较 $r\mid F(m)/g$ 与上述两个局部几何和乘积之间的整除关系。

这两个命题仍待证明，原猜想仍然开放。

## 有限数据核对

[核对程序](check_archive.py) 使用 Flammenkamp 标记为 2022-12-31 的归档，共 **5,932 条**。等价式两边在 **23 条同时为真、5,909 条同时为假，分歧为 0 条**。两边同时为真的记录包括指标 1 的一条、指标 3 的两条、指标 5 的二十条。该归档含 51 条指标 2 的记录，覆盖范围以下载文件实际内容为准。[资料及记录格式](https://wwwhomes.uni-bielefeld.de/achim/mpn.html) · [归档数据](https://wwwhomes.uni-bielefeld.de/achim/mpn.gz)

计算使用归档给出的素因子分解，按整除 $r$ 的素因子分别比较指数，用精确分数计算两个约数和的比值。程序还用这些分解重算每条普通记录的指标，并对以梅森素数压缩保存的完全数检查欧几里得–欧拉形式。它未重新证明档案中每个大因子的素性。下载 `mpn.gz` 后运行以下命令。输入 SHA-256 已固定在脚本中。

```text
python check_archive.py mpn.gz
```

## Lean 核验

固定 Lean 4.33.1、Mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`。上游题面的 Git blob 为 `252ab7ff642ff5d3910fa71070b64e8970d8080b`。[Progress.lean](Progress.lean) 导入约化文件，导出两个直接推论，并打印各定理的公理依赖。两个关于素数和素数幂指标的定理，以及完全数和偶三完全数推论，都已在官方定义上通过 Lean 内核检查，所用公理均为 `[propext, Classical.choice, Quot.sound]`。[上游题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a351458.lean)

```text
python verify.py --fc /path/to/formal-conjectures --statement /path/to/open-math-agents/statements/oeis-a351458.lean
```

`--fc` 指向已准备好 Mathlib 缓存的环境，可用 `--lean` 指定 Lean 可执行文件。公开约化源文件为 [oeis-a351458.R1.lean](oeis-a351458.R1.lean)。

## 上游提交

将余下情形归结为素数幂指标与非素数幂指标的两个整除命题。归约已通过平台检查器的本地核验，PR 页面记录上游的审查和合并状态。[Lean 归约](oeis-a351458.R1.lean) · [Left to Solve PR #172799](https://github.com/lefttosolve2/open-math-agents/pull/172799)
