# Finite results in reciprocal sums and tilings

本仓库给出三组可复算的结果。第一组把互异倒数子集和的公开数表往后推了八项。第二组从铺法推导通式，纠正了原论文中两个与其表格矛盾的公式。第三组计算了允许对角配对的棋盘上，恰有四块骨牌横放或竖放的铺法数。下面链接到英文证明、验证程序和原始题目。

查找题目可从这些 GitHub 项目入手。按编号追踪 Erdős 问题可查 [teorth/erdosproblems](https://github.com/teorth/erdosproblems)。寻找已有 Lean 4 陈述的题目可查 [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)。查整数数列、猜想公式及其出处可用 [oeis/oeisdata](https://github.com/oeis/oeisdata)。按问题族和已知上下界筛选题目可用 [bespokelabsai/conjecture-bench](https://github.com/bespokelabsai/conjecture-bench)。

## 1. Erdős #321 的八个有限值

从 $1,\ldots,N$ 中选出一组分母，要求它的每个子集都有不同的倒数和。最多可以选多少个？记这个最大值为 $R(N)$。例如同时选入 2、3、6 就会失败，因为 $1/2=1/3+1/6$。我们查到的 OEIS 条目及 Cong Lu 的公开计算均列到 $N=54$。[OEIS A391592](https://oeis.org/A391592) · [先前的计算](https://github.com/conglu1997/erdos_321_computation) · [原题及渐近结果](https://www.erdosproblems.com/321)

| $N$ | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $R(N)$ | 37 | 37 | 38 | 39 | 40 | 40 | 41 | 42 |

每个值都有达到它的具体集合和排除更大集合的上界。验证程序只用整数运算。这里计算的是给定 $N$ 的精确最优值，原题页面另行记载了 $N$ 趋于无穷时的增长阶。[证明和见证集合](erdos321.md) · [独立运行的验证程序](check_erdos321.py)

## 2. 四块砖在一点相遇的铺法数

Mathar 的 2013 年预印本按四砖交点的数目统计棋盘铺法。两个很小的棋盘就能检出所印公式的差异。[论文原文](https://arxiv.org/pdf/1311.6135v1)

| 公式 | 棋盘与条件 | 原公式 | 逐格枚举 |
|---|---|---:|---:|
| 猜想 3，式 (16) | $3\times4$ 棋盘铺普通骨牌，恰有一个四砖交点 | 0 | 6 |
| 猜想 12，式 (36) | $3\times2$ 棋盘铺 $1\times3$ 长条砖，恰有两个四砖交点，按对称合并 | 1 | 0 |

两个修正式都对任意棋盘长度成立。三行骨牌的推导还证明了猜想 4。对高度等于砖长的条带，同一个通式推出猜想 1、2、5、7、10、11、13、14、19、20。关于三行骨牌的总等价类数 A232622，Shiqi Liu 已公开证明；本仓库进一步按交点数给出分布。[三行骨牌的证明](three-rows.md) · [直条砖的证明](bars.md) · [Liu 的已有证明](https://github.com/Lshiqi67/domino-tilings-a232622)

## 3. 带对角配对的棋盘

每格与一个水平、竖直或对角相邻的格子配对。下表只数恰有四对水平或竖直相邻、其余全部沿对角线的铺法。A401673 作者公开的完整数表列到 $20\times20$。下列各行各给出一个指定系数。[原条目](https://oeis.org/A401673) · [作者的数表](https://github.com/dawidrylko/lattice-dimers/blob/b4e82fe233a8a6a57c8e7f20939fee494c46b382/oeis/A401673/b401673.txt)

| 棋盘 | 铺法数 |
|---|---:|
| $22\times22$ | 63,709,380,030,587,362 |
| $24\times24$ | 2,341,191,214,149,894,076 |
| $26\times26$ | 85,308,393,340,251,714,942 |

证明给出适用于任意偶数边长矩形的计数公式。三个大棋盘的数值用逐行递推算出。小棋盘另用路径计数和直接枚举交叉核对，并复算了原表中全部九个可比系数。[推导和表格索引](diagonals.md) · [验证程序](check_diagonals.py)

## 本地复算

在仓库根目录用 Python 3.10 或以上版本运行。倒数和、对角配对两个程序只用标准库，另两个程序用 SymPy 做精确多项式运算。以下命令保留 Python 的断言检查。

~~~sh
python -m pip install sympy==1.14.0
python check_erdos321.py
python check_three_rows.py
python check_bars.py
python check_diagonals.py --square 11 12 13
~~~

这些是使用 OpenAI Codex 推导、编写和复核的研究笔记，发布时尚未经同行评审。数表延伸均相对于链接的公开基线；相同结果在其他地方的发表优先权尚未确定。
