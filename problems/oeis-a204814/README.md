# A204814 · Ramanujan 素数组合猜想中的一个统一截断

原题问，对于每个 $n>10000$，能否把 $2n$ 写成两个 Ramanujan 素数的和。令 $D(x)=\pi(x)-\pi(\lfloor x/2\rfloor)$。检验某个候选数是不是 Ramanujan 素数，通常需要对其后的所有整数控制 $D$。[OEIS 条目](https://oeis.org/A204814) · [站内题目](https://lefttosolve.com/p/oeis-a204814)

这里证明了一个无条件引理。对于所有整数 $n>10000$ 和 $x>n^2$，

$$D(x)>\pi(2n).$$

因此，给定和为 $2n$ 的候选数 $p,q$，在本题的严格阈值检验中，只需对每个候选 $r$ 检查 $r\le x\le n^2$ 是否均有 $D(x)>D(r-1)$。在截断点以远，上述引理与 $D(r-1)\le\pi(2n)$ 已经给出严格不等式。每个固定 $n$ 的候选验证成为有限计算，寻找适用于**所有** $n$ 的一对 $p,q$ 仍待解决。

证明保留了中央二项式系数分解中 $(t,2t]$ 的素因子个数。结合显式实数估计可得，对于 $t\ge32768$，

$$\pi(2t)-\pi(t)>2\lfloor\sqrt{2t}\rfloor.$$

取 $t=\lfloor x/2\rfloor$ 后，$n\le\lfloor\sqrt{2t}\rfloor$ 且 $\pi(2n)\le2n$，即得结论。Lean 检查覆盖了两个不等式和截断推论。代码基于 Mathlib 中 Patrick Stevens、Bolton Bailey 的 Bertrand 证明改写。关于 Ramanujan 素数位置，Sondow 早已有强于平方截断的结果，本次贡献是对该归约所需估计的独立形式化。[Mathlib 原文件](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Bertrand.lean) · [Sondow 论文](https://arxiv.org/abs/0907.5232)

使用 Lean 4.33.1 和 Mathlib v4.33.1，在装有 Mathlib 的 Lake 项目中运行 `lake env lean <本目录>/PrimeTail.lean`。[Lean 证明](PrimeTail.lean) · [上游许可](../../third-party/mathlib/LICENSE)

[返回项目目录](../../README.md)
