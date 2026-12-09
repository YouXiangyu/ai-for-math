# 从逐个参数到密度为 1 的证明稿

**这是一份待进一步审核的数学推导。** 令 $E(N)$ 为 $n\le N$ 中平方自由、与 290 互素，但不存在下述低维 Selmer 纤维的参数个数。这里允许所有有理斜率。证明稿主张

$$E(N)=o(N).$$

结合 [Colliot-Thélène 与 Skorobogatov 的推论 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6)，这将推出在合格参数中，有整数解的参数所占比例趋于 1。所引推论依赖近期低余秩预印本。这里没有重新验证其完整证明。以下材料尚未经过独立同行评议，也没有在 Lean 中完整形式化。

**为什么还不能宣布原题解决。** 即使稀疏到只有平方数那么多，例外集合也可能是无穷集。上述极限既不说明例外为空，也不给出一个能穷举完所有例外的位置。对任意点名的 $n$，[另一份条件推导](../conditional/README.md)仍有同时取素数值的缺口。

## 阅读顺序

从[完整主稿 AlmostAll.md](AlmostAll.md)开始。除专门说明外，主稿中的 $N$ 表示待计数整数的上界，$Y$ 是辅助斜率的高度。独立引理可能用 $X$ 表示同一高度、用 $N$ 或 $M$ 表示差 $a-b$，应按每篇开头的定义阅读。

| 需要核查的环节 | 文件 |
| --- | --- |
| 如何由二下降得到原四次方程的解 | [覆盖方程与文献依赖](../selmer/README.md)、[双向整数变换](../selmer/Cover.lean) |
| 带权斜率的数量下界与变动模数的误差 | [WeightedLower](WeightedLower.md)、[固定和时的估计](FixedPMean.md) |
| 两组符号矩阵的秩，对重合素因子的控制 | [WeightedRankSieve](WeightedRankSieve.md)、[DisjointSupports](DisjointSupports.md) |
| 局部群、调整剩余符号、固定个数的素因子 | [Projection](Projection.md)、[PrimeTwist](PrimeTwist.md) |
| 任意多个素因子的筛选及最后一个素因子 | [AdaptiveTwist](AdaptiveTwist.md)、[MediumPrimes](MediumPrimes.md) |

各独立引理保留了自己的假设。主稿第 2、3 节用于提供初始化所需的下界和秩估计，第 4、5 节处理逐轮保留的权重和斜率支撑的交叠，第 6 节才对最后一个素因子作计数。主稿使用较保守的异常比例上界 $\exp(-5\lambda)$，其中 $\lambda=\log\log N$。

## 有限检查的用途

在此目录中运行 `python -B check_local_bounds.py` 和 `python -B verify_projection.py`。前者只检查有限个局部密度与权函数不等式。后者还会读取上一级 [selmer](../selmer/) 的证书，复核 38 个实例的群维数。有限检查不能验证渐近估计。使用 Python 3.10 或以上的普通模式。

[回到 MO 506803](../README.md)
