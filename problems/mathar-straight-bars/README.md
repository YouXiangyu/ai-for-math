# Mathar · 直条砖的四砖交点

用 $1\times s$ 长条砖铺满 $s\times n$ 的棋盘。原论文式 (36) 预测，$3\times2$ 棋盘上有一种铺法恰有两个四砖交点。但棋盘只容得下两块砖，实际计数为 0。下面给出修正后的公式，并推导任意砖长、棋盘长度和交点数的计数公式。

在本目录运行以下命令即可复算（使用 SymPy 1.14.0）。

~~~sh
python check_bars.py
~~~

[返回项目目录](../../README.md)

## Four-tile junctions in strips tiled by straight bars

Let $s\ge2$. Tile an $s\times n$ rectangle with $1\times s$ bars in either orientation. A *junction* is an interior lattice point incident with four different tiles. We give generating functions by width and by junction count, both for tilings in a fixed frame and up to all symmetries of the board. They prove the formulas in Mathar's Conjectures 1, 2, 5, 7, 10, 11, 13, 14, 19 and 20, and give a counterexample and replacement for Conjecture 12. These numbers refer to the author's 2013 preprint. [Mathar, original statements and tables](https://arxiv.org/pdf/1311.6135)

## The word encoded by a tiling

At the left boundary, a vertical bar fills the whole first column. Call it $A$, of width 1. If there is no vertical bar there, all $s$ cells in that column must start horizontal bars. Together they form an $s\times s$ block $B$, of width $s$. Removing the first block and repeating gives a bijection with words in $A,B$, including the empty word for $n=0$.

Inside either block there are no junctions. On the boundary between two blocks, a vertical bar occupies both cells above and below each interior lattice point on its side. Thus a junction can only occur at a $BB$ boundary, and each such boundary contributes exactly $s-1$. Occurrences overlap. For example, $BBB$ has two $BB$ boundaries and gives $2(s-1)$ junctions.

Write $z$ for width and $u$ for the number of $BB$ boundaries. Replacing $u$ by $v^{s-1}$ marks individual junctions. Define $F_s(z,u)$ to count all words, $H_s$ to count the empty word and words ending in $A$, and $J_s$ to count words ending in $B$. Appending the final letter gives

$$
H_s=1+zF_s,\qquad J_s=z^s(H_s+uJ_s),\qquad F_s=H_s+J_s .
$$

Writing $D_s(z)=1-z-z^{s+1}$ gives

$$
F_s(z,u)=\frac{1+z^s(1-u)}{D_s(z)-(1-z)z^s u}.
$$

Expanding the denominator as a geometric series in $u$ yields

$$
[u^0]F_s=\frac{1+z^s}{D_s(z)},\qquad
[u^k]F_s=\frac{z^{s(k+1)}(1-z)^{k-1}}{D_s(z)^{k+1}}\quad(k\ge1).
$$

The coefficient for any junction count indivisible by $s-1$ is zero.

## Reflections, palindromes and square boards

For a nonsquare rectangle, reflection exchanging top and bottom fixes every block. Reflection exchanging left and right reverses the word, and the half-turn has the same effect. Hence a symmetry class is a word paired with its reversal. If $n=s$, the words $A^s$ and $B$ are the two tilings. A quarter-turn interchanges them, so the square contributes one fewer class with zero junctions.

Let $P_s(z,u)$ count palindromic words, and abbreviate $F'=F_s(z^2,u^2)$, $H'=H_s(z^2,u^2)$ and $J'=J_s(z^2,u^2)$. Reflecting the left half doubles both its width and its internal $BB$ count. For an even number of letters the centre is a cut, and contributes one extra $BB$ exactly when the left half ends in $B$. A central $A$ contributes none. A central $B$ contributes two additional $BB$ boundaries precisely when the left half ends in $B$. These alternatives give

$$
P_s=(H'+uJ')+zF'+z^s(H'+u^2J'),\qquad
O_s(z,u)=\frac{F_s(z,u)+P_s(z,u)}2-z^s ,
$$

where $O_s$ counts tilings up to all board symmetries. This handles the empty tiling as well.

For zero $BB$ boundaries, $H_s(z,0)=1/D_s(z)$. For exactly one $BB$, a palindrome has the form $wBBw^{\mathrm{rev}}$, where $w$ is empty or ends in $A$ and contains no $BB$. Substitution yields

$$
\begin{aligned}
O_s(z,1)&=\tfrac12\left(\frac1{1-z-z^s}+
                 \frac{1+z+z^s}{1-z^2-z^{2s}}\right)-z^s,\\
[u^0]O_s&=\tfrac12\left(\frac{1+z^s}{D_s(z)}
                   +\frac{1+z+z^s+z^{2s+1}}{D_s(z^2)}\right)-z^s,\\
[u^1]O_s&=\frac{z^{2s}}2\left(\frac1{D_s(z)^2}+\frac1{D_s(z^2)}\right).
\end{aligned}
$$

## Comparison with the printed conjectures

| Mathar conjectures | Bars | Statistic | Specialization |
|---|---|---|---|
| 1, 2 | Dominoes, $s=2$ | One or two junctions, fixed frame | $[u]F_2$, $[u^2]F_2$ |
| 5 | Dominoes, $s=2$ | One junction, up to symmetry | $[u]O_2$ |
| 7 | Trominoes, $s=3$ | Every positive junction count, fixed frame | $[u^k]F_3$ for $2k$ junctions, zero for odd counts |
| 10, 11 | Trominoes, $s=3$ | All tilings or zero junctions, up to symmetry | $O_3(z,1)$, $[u^0]O_3$ |
| 12 | Trominoes, $s=3$ | Two junctions, up to symmetry | Corrected by $[u]O_3$ below |
| 13, 14 | Tetrominoes, $s=4$ | Three or six junctions, fixed frame | $[u]F_4$, $[u^2]F_4$ |
| 19, 20 | Tetrominoes, $s=4$ | Zero or three junctions, up to symmetry | $[u^0]O_4$, $[u]O_4$ |

For example, the factorization $D_4(z)=(1-z+z^2)(1-z^2-z^3)$ yields the denominators of Conjectures 13 and 14. The companion script checks the longer partial-fraction identity in Conjecture 19 and the factored identities in Conjectures 5 and 20 by clearing denominators.

### A sign in Conjecture 12

Equation (36), page 17, predicts one symmetry class with two junctions on the $3\times2$ rectangle. The only tiling has two vertical trominoes and zero junctions. The paper's own Table 25 gives zero in the two-junction column for width 2 and one for width 6. [Equation (36)](https://arxiv.org/pdf/1311.6135#page=17) · [Table 25](https://arxiv.org/pdf/1311.6135#page=18)

Put $D=1-z-z^4$. The printed expression and its correction differ by a whole series,

$$
\begin{aligned}
G_{\rm printed}
 &=\frac{z^2}{2}\left(\frac{1-z}{D^2}+\frac1D+
                         \frac{z^4}{1-z^2-z^8}\right),\\
G_{\rm correct}
 &=[u]O_3=\frac{z^6}{2}\left(\frac1{D^2}+\frac1{1-z^2-z^8}\right),\\
G_{\rm printed}-G_{\rm correct}&=\frac{z^2}{D}.
\end{aligned}
$$

Changing the sign before $1/D$ from plus to minus repairs the equation, since $(1-z)-D=z^4$. The corrected counts at widths 6 through 12 are $1,1,2,2,4,6,10$.

## Related work and verification

Mathar reported numerical tables and conjectured these individual formulas. His follow-up derives transfer matrices for ordinary counts in a fixed frame. Ruskey and Woodcock give a decomposition and symmetry counts for fixed-height *tatami domino* tilings, which require zero four-tile junctions. Two of the related unrefined sequences already had generating functions in the OEIS, as noted in Mathar's discussion. Counting occurrences of a consecutive pattern in words is classical. The calculations above use the specific identification of $BB$ with $s-1$ junctions. [Mathar's 2014 follow-up, §1](https://arxiv.org/pdf/1406.7788#page=1) · [Ruskey and Woodcock (2009)](https://doi.org/10.37236/215) · [OEIS A102543](https://oeis.org/A102543) · [OEIS A192928](https://oeis.org/A192928) · [Noonan and Zeilberger](https://arxiv.org/abs/math/9806036)

Run `python check_bars.py` with SymPy installed. The script tiles actual cells, counts junctions from the identities of the four incident tiles, and groups tilings under coordinate transformations. It compares the full junction distributions against the formulas for $s=2,3,4$ and $0\le n\le12$. The algebra above establishes the results for every width. [Verification script](check_bars.py)
