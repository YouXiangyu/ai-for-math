# Erdős #321 · 互异倒数子集和

从 $1,\ldots,N$ 中选一些分母，使不同子集的倒数和都不相同。例如，$1/2=1/3+1/6$，所以 2、3、6 不能同时入选。下面给出 $N=55,\ldots,62$ 的八个精确最优值，以及达到它们的集合和排除更大集合的证明。

在本目录运行以下命令即可复算。

~~~sh
python check_erdos321.py
~~~

[返回项目目录](../../README.md)

## Eight exact values for reciprocal subset sums

Let $R(N)$ be the maximum size of a subset $A$ of $\{1,\ldots,N\}$ for which all $2^{|A|}$ sums of the reciprocals of subsets of $A$ are different. Two equal sums can be cancelled on their intersection, so this is equivalent to requiring that every relation $\sum_{d\in A}\varepsilon_d/d=0$ with $\varepsilon_d\in\{-1,0,1\}$ has all coefficients zero. Call such a set *admissible*.

| $N$ | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $R(N)$ | 37 | 37 | 38 | 39 | 40 | 40 | 41 | 42 |

These eight values extend the table through 54 in the January 2026 OEIS record and in Cong Lu's computation. The question originates in Erdős–Graham, *Old and new problems and results in combinatorial number theory* (1980), p. 43. The Erdős Problems site records a separate order-of-growth result in its July 2026 update. The present calculation determines finite maxima. [OEIS A391592, pinned export](https://github.com/oeis/oeisdata/blob/071d4fe45d9e0b64ea357e451e5d228e0c70315e/seq/A391/A391592.seq) · [Lu's earlier table](https://github.com/conglu1997/erdos_321_computation/tree/cb2d1ed57c90e2521dfbec9359340a2068648d9f) · [Erdős Problem 321](https://www.erdosproblems.com/321) · [Original computational discussion](https://github.com/teorth/erdosproblems/issues/161)

## A lower witness for all eight values

Take the following single set $W$ of 42 denominators. Its first 37 entries are Lu's published witness at $N=54$. For each $N$ in the table, take $W\cap[1,N]$. [Lu's original witness](https://github.com/conglu1997/erdos_321_computation/blob/cb2d1ed57c90e2521dfbec9359340a2068648d9f/certificates/R_54.json)

~~~text
1, 2, 4, 8, 9, 13, 17, 18, 19, 22, 23, 25, 26, 28, 29, 31,
32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48,
49, 50, 51, 52, 53, 54, 57, 58, 59, 61, 62
~~~

The verifier checks admissibility directly. Multiply a hypothetical signed relation by the least common multiple $L$ of the remaining denominators. Modulo a prime $p$, only terms with $p\nmid L/d$ contribute. Enumerate all choices of their signs. A denominator whose coefficient is zero in every modular solution must have coefficient zero in every rational relation, so it can be removed and $L$ can be recomputed. Repeating this leaves $\{1,2,4,9,18,36\}$. Multiplication by 36 turns their reciprocals into the weights $\{36,18,9,4,2,1\}$. In ascending order, each weight exceeds the sum of its predecessors, so all 64 subset sums are distinct.

## A common upper bound

Consider the following 39-element set $C$.

~~~text
1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18,
20, 21, 22, 24, 26, 27, 28, 30, 33, 35, 36, 39, 40, 42, 44,
45, 48, 52, 54, 55, 56, 60
~~~

**Finite lemma.** Every 20-element subset of $C$ contains two different subsets with the same reciprocal sum. This is the sole exhaustive upper-bound calculation.

Consequently any admissible subset of $[1,N]$ takes at most 19 elements from $C$, and at most $N-|C\cap[1,N]|$ elements from its complement. For $N=55,\ldots,62$, the complement sizes are $18,18,19,20,21,21,22,23$. Adding 19 gives the claimed values, attained by the lower witnesses.

### How the verifier proves the finite lemma

1. It scales all reciprocals in $C$ to positive integer weights. It computes short signed relations by matching the absolute values of signed sums on two **disjoint** supports of up to three terms each. A zero signed sum is also a relation on its own. Every support produced is forbidden in an admissible set. It discards supports containing an earlier forbidden support.
2. It searches for a 20-element subset. Each branch either includes or excludes one undecided denominator. Including it removes that denominator from each outstanding forbidden support. Excluding it satisfies every constraint whose support contains it. An empty residual support rules out a branch. A singleton residual support forces that denominator out. In a family of pairwise disjoint residual supports, each support requires a separate exclusion. These rules preserve all possible solutions.
3. Every surviving target-sized candidate is checked with exact integer subset sums. Starting with bit 0 set, adding a weight $w$ shifts the current bitset by $w$. An overlap with the old bitset gives two distinct subsets of equal weight. If there is no overlap, the union gives all subset sums after processing $w$. Thus the initial list of short relations can accelerate the proof without having to contain every relation.

Run the standalone checker with Python 3.10 or newer from this directory.

~~~sh
python check_erdos321.py
~~~

The standard-library checker generates 1,086 forbidden supports, visits 350,211 search nodes, and directly checks 47,173 surviving target-size candidates for a subset-sum collision. All eight lower and upper bounds agree. [Verification source](check_erdos321.py)
