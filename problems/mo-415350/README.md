# MathOverflow 415350：排除一千万个正参数

Joe Shipman 问是否存在正整数 $x,y,k$，满足 $k<x$ 及

$$
x^3+1=(x-k)y^3.
$$

本项目穷尽了 **$1\le k\le10{,}000{,}000$** 的所有可能，未发现解。该范围内共有 **1,806,377,087** 个正因子候选，**36,348,000** 个通过立方剩余筛选，随后全部接受了 GMP 精确整数立方根检查。每个 $k$ 都覆盖所有正整数 $x,y$。若原方程有解，必有 $k>10{,}000{,}000$。

castor 于 2022 年 2 月 6 日在原题评论中给出了固定 $k$ 的因子恒等式，报告排除 $1\le k\le30{,}000$。本项目以那条公开记录为比较基线，将上限提高到其 $333\frac13$ 倍。一般情形仍开放，更大范围搜索的历史优先性未经核定。[MathOverflow 原题及评论](https://mathoverflow.net/questions/415350/simple-diophantine-equation) · [Left to Solve 题面](https://lefttosolve.com/api/problems/mo-415350)

## 为什么枚举有穷且完整

设 $d=x-k>0$，$C=k^3+1$。展开得到

$$
(k+d)^3+1=d(d^2+3kd+3k^2)+C.
$$

因此 $d\mid C$。反过来，对 $C$ 的每个正因子 $d$，计算

$$
v=d^2+3kd+3k^2+C/d.
$$

若 $v=y^3$，则 $x=k+d$ 与 $y$ 就给出原方程的正整数解。这两个方向由 Lean 定理 `CubePlusOne.divisor_criterion` 检查。全区间运行是独立的 C++ 精确计算。

## 计算与交叉核对

程序分解 $C=(k+1)(k^2-k+1)$。一次最小素因子筛处理第一项。第二项用分段筛处理。模 $3$ 的唯一根为 $2$。对其他素数 $p$，若 $k^2-k+1\equiv0\pmod p$，则 $-k$ 是非平凡三次单位根，因而 $p\equiv1\pmod3$。在这种情况下，两根正是两个非平凡三次单位根的相反数。程序剥去每个命中素数的全部重数。筛到区间上端后，剩余因子为 $1$ 或素数，因为 $\sqrt{k^2-k+1}\le k$。两项共有的素因子会合并重数，展开全部不同正因子前会核对分解乘积。

程序枚举模 $7\cdot9\cdot13\cdot19\cdot31=482391$ 的全部立方剩余，用它排除不可能的候选。对通过筛选的候选用 GMP 直接判断整数立方根是否整除到没有余量。$k^2-k+1$ 使用无符号 64 位，$C$ 及其每个因子使用无符号 128 位，最终的 $v$ 和立方根检查使用任意精度整数。

第二份程序调用 SymPy 对每个 $k^3+1$ 做通用因子枚举，直接计算 $(x^3+1)/d$，对每个候选都做整数立方根检查。两个程序在完整历史区间及四段高位样本上得到相同的候选数、筛选后数目与解数。独立复核覆盖 30,400 个 $k$，包括 $k^3+1$ 穿过 $2^{64}$ 的边界。全区间主程序另做了一次分段运行，各段合计与最终单次运行完全一致。详见 [verification.txt](verification.txt)。

## 复算

在安装 GCC 和 GMP 开发库的环境中执行以下命令。MinGW 的命令也相同，运行程序时可写成 `./search.exe`。

```sh
g++ -std=c++17 -O3 -Wall -Wextra search.cpp -lgmpxx -lgmp -o search
./search 1 10000000
```

独立复核使用 Python 3 和 SymPy 1.14.0。在本目录执行

```sh
python reference.py 1 30000
python reference.py 2642195 2642294
```

Lean 使用 4.33.1、Mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`。在该已构建的 Lean 项目目录中运行

```sh
lake env lean /absolute/path/to/DivisorCriterion.lean
```
