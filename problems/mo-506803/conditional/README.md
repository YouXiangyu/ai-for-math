# 定点证明的条件和仍未解决的部分

**目标。** 对每个平方自由、与 290 互素的正整数 $n$，证明存在整数 $x,y,z,d$，满足 $d\ne0$ 且 $x^4+y^4+z^4=2n^2d^4$。当 $n=1$ 可取 $(1,1,0,1)$。

**目前的缺口。** 对每一个给定的 $n>1$，我们能构造一组六个多项式和一个等差数列，证明只要这六个多项式在同一项上同时取合适的素数值，便能把相应的 2-Selmer 群维数压到 3。[Schinzel 假设 H](https://www.math.univ-paris13.fr/~wittenberg/hww.pdf#page=2)足以给出这样的输入。它本身仍然是猜想。我们没有证明任意 $n$ 的这组多项式一定能同时取到素数值。

## 证明如何分工

1. [同余条件和逐处可解性](SchinzelFibres.md)给出三种 3 进情形、特殊素数和其余各处的构造。这一阶段单独处理五个多项式。
2. [二下降和辅助素数](SelmerDescent.md)加入第六个多项式。利用二次互反律和 Hilbert 符号配对，选出有限多个额外的素数条件。第 6 节给出只需最终一组素数值的判据。引用 [Colliot-Thélène 与 Skorobogatov 的推论 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6) 后，满足判据的参数有解。这一推论依赖近期的低余秩预印本。
3. [可变分母](MovingDenominator.md)允许用四个线性式和三个二元二次式。[一项范数的路线](OneNormReduction.md)说明现有文献能同时控制哪些式子。[两项范数的路线](../descent/TwoNorms.md)使用另一套斜率，不能把两套斜率各自的结论直接合并。
4. [二下降归约的官方提交](https://github.com/lefttosolve2/open-math-agents/pull/239563)将 H3 分成选择小 Selmer 纤维和低余秩情形的局部到整体定理。两条假设都仍需给出独立的 Lean 证明。文件只证明了它们足以推出 H3。前一条[多项式族归约](https://github.com/lefttosolve2/open-math-agents/pull/238761)与此独立。

## 怎样复核

在本目录使用 Python 3.10 或以上版本，安装有 SymPy 并保留同一项目中的 [selmer](../selmer/) 目录。按普通模式运行，保留程序中的断言。

```sh
python -B symbolic_selmer.py 3 11 33 41 1019
python -B verify_terminal.py
```

第一条命令只生成同余类和应满足的条件。第二条复核 $3,11,33,41,77,1019,1157,1193$ 八个已经找到的输入，不重跑大规模搜索。它递归分解每个候选素数减一的结果，并通过 Lucas 判据逐个验证素性，再独立计算实际纤维的局部 Kummer 像和 Selmer 维数。对这些例子无需假设多项式一定会取素数值，最后一步仍引用上述预印本。单独测试 $n=41$ 时，第一个剩余类在搜索范围内未命中，证书使用第二个可行的剩余类。

[返回本题](../README.md) · [二下降的显式计算](../selmer/README.md)
