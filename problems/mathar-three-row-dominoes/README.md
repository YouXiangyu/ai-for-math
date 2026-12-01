# Mathar · 三行骨牌的四砖交点

用 $1\times2$ 骨牌铺满三行棋盘，有多少种铺法恰好出现一个四砖交点？在 $3\times4$ 棋盘上，原论文的表格给出 6 种，式 (16) 却给出 0 种。下面从铺法推导适用于所有长度的修正式，并计算按对称性合并后的交点分布。

在本目录运行以下命令即可复算（使用 SymPy 1.14.0）。

~~~sh
python check_three_rows.py
~~~

[返回项目目录](../../README.md)

## Counting four-way junctions in three-row domino tilings

Place unlabelled $1\times2$ dominoes on a $3\times 2n$ rectangle, allowing both orientations and covering each cell exactly once. A *junction* is an interior grid vertex incident with four distinct dominoes. Let $f_{n,t}$ count tilings with $t$ junctions and let $o_{n,t}$ count their classes under the symmetries of the rectangle. In both counts the empty board contributes one. Write $x$ for **half** the length and $y$ for the number of junctions.

For a first example, the eleven tilings of the $3\times4$ board split into four with zero junctions, six with one, and one with two. Equation (16) of Mathar's 2013 preprint gives zero for the middle count. Its Table 2 gives six. Below we derive the corrected equation, prove equation (17) for two junctions, and give a generating function for symmetry classes with any specified junction count. [Mathar, §§2.1–2.2, Tables 2 and 10](https://arxiv.org/pdf/1311.6135v1)

## A unique word for each tiling

Cut at every vertical grid line that crosses no domino. The resulting nonempty blocks have even length, since the area of each is even. Use the following alphabet.

- $N$ is a stack of three horizontal dominoes of length two.
- $U_k$ has length $2k$ and starts with a vertical domino joining the upper two rows. $D_k$ is its reflection in the horizontal axis, for every $k\ge1$.

To see that this list is exhaustive, inspect the first column. It has either three outgoing horizontal dominoes, which give $N$, or a vertical domino and one outgoing horizontal domino. In the upper-vertical case, the next column receives that horizontal domino in its bottom row. Its two free cells can be joined vertically to finish the block, or can both extend horizontally. In the latter case the following column must start a horizontal domino in the bottom row, returning to the previous boundary state. Thus each chosen length determines exactly one block. The lower-vertical case follows by reflection. Conversely every concatenation is a tiling, and cutting recovers that word.

Each block looks the same when its columns are reversed. Reversing the rows exchanges $U_k,D_k$ and fixes $N$. This decomposition and its application to the **unrefined** orbit count already appear in Shiqi Liu's work on A232622. The statistic tracked below is the number of four-way junctions. [Liu, block proof and unrefined generating function](https://github.com/Lshiqi67/domino-tilings-a232622)

## Count with the board held fixed

The intrinsic junction count of $U_k$ or $D_k$ is $\max(k-2,0)$. Indeed, in $U_k$ a junction can occur only between the upper two rows on cuts crossed by the bottom horizontal domino alone. The first and last such cuts are protected by the vertical domino at the corresponding end. This leaves $k-2$ for $k\ge2$, and none for $k=1$. The neutral block has none.

At a seam, each of the two row gaps gives a junction precisely when neither neighboring block ends there in a vertical domino across that gap. Thus the seam counts are 2 for $NN$, 1 for $NU,ND,UU,DD$ (and their reversals), and 0 for $UD,DU$. These rules count every interior vertex exactly once.

Set $p=x$ and $b=x+x^2/(1-xy)$, the weight sums for $N$ and for **one** of the two colored types. Let $E_N,E_C$ count nonempty words ending in $N$ and in either colored type, respectively. The rules above give

$$
(E_N,E_C)=(p,2b)(I-M)^{-1},\qquad
M=\begin{pmatrix}p y^2&2b y\\p y&b(1+y)\end{pmatrix}.
$$

Indeed, the initial vector chooses the first block. Each subsequent multiplication appends one block and accounts for its left seam. The matrix has zero constant term in $x$, so the inverse is the formal sum of all its nonnegative powers. In particular $F(x,y)=\sum f_{n,t}x^n y^t=1+E_N+E_C$.

Put $d=1-x-x^2$. Extracting the first two positive powers of $y$ gives

$$
[y]F=\frac{2x^2(3+3x-3x^2-2x^3)}{d^2},\qquad
[y^2]F=x^2+\frac{2x^3(6+11x-9x^2-12x^3-x^4+x^5)}{d^3}.
$$

Substitute $x=z^2$ to obtain generating functions by actual board length. The first expression changes the prefactor of Mathar's (16) from $2z^6$ to $2z^4$. The second yields (17) exactly. For the example $n=2$, two single-block words have no junction. Among the nine two-block words, $UD,DU$ have none, $NN$ has two, and the other six have one. Here the colored single letters in a two-block word all have $k=1$.

## Count up to rectangle symmetries

There are four symmetries for every nonempty board because 3 is odd and $2n$ is even. Denote by $H$ the generating function of tilings fixed by reversing rows, by $P$ that for reversing columns, and by $Q$ that for reversing both. Their coefficients retain the junction count.

Row reversal fixes only words made of $N$'s. Hence $H=1+p/(1-xy^2)$. For the two remaining symmetries write

$$
e=E_N(x^2,y^2),\qquad c=E_C(x^2,y^2).
$$

The substitutions double the lengths and the junction counts of the two copies of a half-word, including its internal seams. Only seams at the center and an optional central block remain to count. For an empty half-word, the weights are $1+p+2b$ for $P$ and $1+p$ for $Q$. For a nonempty half-word the table gives all possible center weights. The first term in each cell is for an empty center.

| Last block of the half-word | Column reversal $P$ | Row and column reversal $Q$ |
|---|---|---|
| $N$ | $y^2+p y^4+2b y^2$ | $y^2+p y^4$ |
| Colored | $y+p y^2+b(y^2+1)$ | $1+p y^2$ |

For instance, with a colored last block and an empty center, the mirror under $P$ has the same color and contributes one junction. Under $Q$ it has the opposite color and contributes none. A central colored block is available only for $P$; the two seams around it contribute either zero or two junctions when the half-word ends in a colored block. Adding each column weighted by $e,c$ to its empty-half contribution gives $P,Q$. The orbit generating function is

$$
\sum_{n,t\ge0}o_{n,t}x^n y^t=\frac{F+H+P+Q}{4}.
$$

This follows by the orbit-counting lemma applied separately at each $n,t$, since all symmetries preserve the number of junctions. At $n=0$ all four operations fix the empty tiling. For $n=2$ the orbit counts by increasing $t$ are $2,2,1$.

As a check, summing over all junction counts ($y=1$) simplifies the last expression to

$$
\frac{1-3x-4x^2+10x^3-4x^5+x^6}
{(1-x)(1-4x+x^2)(1-4x^2+x^4)}.
$$

This recovers Mathar's (26) after $x=z^2$ and the known formula for OEIS A232622. Ruskey and Woodcock give prior results for the specialization with no junctions. [OEIS A232622](https://oeis.org/A232622) · [Liu's proof](https://github.com/Lshiqi67/domino-tilings-a232622) · [Ruskey and Woodcock, *Counting Fixed-Height Tatami Tilings*](https://doi.org/10.37236/215)

The companion program checks the rational identities symbolically. It independently places dominoes cell by cell, counts distinct tile labels around each interior vertex, and tests each geometric symmetry on the resulting placements. [Verification program](check_three_rows.py)
