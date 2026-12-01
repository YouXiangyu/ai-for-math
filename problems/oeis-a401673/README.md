# OEIS A401673 · 恰有四对横竖配对的棋盘

每格与一个相邻格子配对，可以横放、竖放或沿对角线。这里数恰好有四对横放或竖放的情形。作者的公开数表列到 $20\times20$，下文给出偶数边长矩形的计数公式，并列出 $22\times22$、$24\times24$ 和 $26\times26$ 棋盘的这一项计数。

在本目录运行以下命令即可复算。

~~~sh
python check_diagonals.py --square 11 12 13
~~~

[返回项目目录](../../README.md)

## Four straight pieces in a king-grid tiling

Dawid Ryłko's A401673 counts perfect matchings of the $2n\times 2n$ king grid by their number of diagonal edges. Each cell belongs to one piece. Diagonal pieces can cross. The entry counts a tiling in its given position, so a rotated copy can be a different tiling. Write $T(n,k)$ for the count with $2k$ diagonal edges. The third coefficient from the top, $T(n,n^2-2)$, counts tilings with exactly four straight edges. [OEIS A401673](https://oeis.org/A401673) · [Definition of domicule tilings](https://oeis.org/A239264)

The results below give a finite formula for this coefficient on every even rectangle and the following square counts. The author's published table runs through $n=10$. The next three values concern one coefficient in each row. Global priority for these values or formulas has not been established. [Author's archived table](https://github.com/dawidrylko/lattice-dimers/blob/b4e82fe233a8a6a57c8e7f20939fee494c46b382/oeis/A401673/b401673.txt)

| $n$ | Board | Flattened index in A401673 | $T(n,n^2-2)$ |
|---:|---:|---:|---:|
| 10 | $20\times20$ | 393 | 1,715,396,575,724,081 |
| 11 | $22\times22$ | 515 | 63,709,380,030,587,362 |
| 12 | $24\times24$ | 660 | 2,341,191,214,149,894,076 |
| 13 | $26\times26$ | 830 | 85,308,393,340,251,714,942 |

There are earlier proofs of the all-diagonal and two-straight counts, including a Lean proof for even rectangles in the author's repository. The four-straight count requires an additional case in which the two orientations coexist. [Earlier square proof](https://github.com/derekblair/math-proofs/pull/31) · [Author repository, rectangle proof](https://github.com/dawidrylko/lattice-dimers/pull/186)

## Splitting the coefficient by orientation

Use zero-based row and column coordinates on a $2a\times 2b$ board, with $a,b\ge1$. The numbers of cells in even and odd rows are equal. Vertical and diagonal pieces use one cell in each row parity. Thus the number of horizontal pieces in even rows must equal the number in odd rows. The same reasoning with columns applies to vertical pieces.

Consequently four straight edges can split as four horizontal, four vertical, or two of each. Let $H_d(a,b)$ count tilings with $2d$ horizontal pieces and all other pieces diagonal, and let $M(a,b)$ count the two-of-each case. The count with four straight edges is

$$H_2(a,b)+H_2(b,a)+M(a,b).$$

### One orientation for any number of straight pieces

When all straight pieces are horizontal, every piece joins adjacent columns. The first column must match into the second, filling it, and induction pairs the remaining columns into consecutive stripes. In one stripe the matched row indices form a permutation $\pi$ of $2a$ indices with $|\pi(i)-i|\le1$. Its first index is either fixed or exchanges with the second index. Removing the used indices and repeating shows that the permutation is a sequence of fixed points and adjacent transpositions. A fixed point is one horizontal piece. A transposition is a crossed pair of diagonals.

With $2j$ fixed points there are $a-j$ transpositions and $a+j$ objects in that sequence, giving $\binom{a+j}{2j}$ arrangements. Independence of the $b$ stripes gives the polynomial formula

$$H_d(a,b)=[z^d]\left(\sum_{j=0}^a\binom{a+j}{2j}z^j\right)^b.$$

In particular $H_2(a,b)=b\binom{a+2}{4}+\binom b2\binom{a+1}{2}^2$, with out-of-range binomial coefficients equal to zero.

## A Delannoy-path formula for the mixed case

Choose one horizontal edge in each row parity and one vertical edge in each column parity. Discard choices whose endpoints overlap. Each admissible tiling has just one such choice. After removing the eight covered cells the two checkerboard colors can be completed independently using diagonal edges.

Partition the board into its aligned $2\times2$ blocks, indexed by $(i,j)=(\lfloor r/2\rfloor,\lfloor c/2\rfloor)$. Fix a checkerboard color $\epsilon=(r+c)\bmod2$. Each block contains one cell of this color in an even row and one in an odd row. The diagonal between them is the reference match. Give the block coordinates $(-i,-j)$ for $\epsilon=0$ and $(-i,j)$ for $\epsilon=1$.

Orient each possible matching edge from the even-row cell to the odd-row cell and identify both cells of a block with its block vertex. A reference match stays at this vertex. All other permitted edges are steps $(1,0),(0,1),(1,1)$ inside the block rectangle. This follows by listing the four diagonal neighbors of the even-row cell. For color zero it is the northwest corner of its block, for color one the northeast corner.

An odd-row deletion removes an incoming edge requirement and makes a path start. An even-row deletion removes an outgoing edge requirement and makes a path end. If the numbers of starts and ends differ, the completion count is zero. There are four deleted cells of each checkerboard color, so in the balanced case there are exactly two starts and two ends.

In a completion every remaining block vertex uses its reference match or belongs to one of two disjoint directed paths from the starts to the ends. Indeed, on vertices using a non-reference edge the in-degree and out-degree are each one except where a cell is missing. The steps increase the coordinate sum and hence exclude nontrivial directed cycles. If both cells of a block are deleted it gives a forced length-zero path. Conversely every such pair of vertex-disjoint paths specifies its non-reference matches and leaves a unique reference match at every unused vertex. This gives a bijection.

### Evaluating two paths

For vertices $p,q$ let $D(p,q)$ count paths with the three permitted steps, including a length-zero path. If $q-p=(x,y)$ has a negative coordinate set $D(p,q)=0$. Otherwise

$$D(p,q)=\sum_{j=0}^{\min(x,y)}\binom{x}{j}\binom{y}{j}2^j.$$

For example the bivariate generating function is $(1-X-Y-XY)^{-1}$. Expanding this as a geometric series in $2XY/((1-X)(1-Y))$ gives the displayed sum.

For two starts $s,t$ and ends $u,v$, order vertices coordinatewise and write $w<z$ when $w\le z$ and $w\ne z$. Within the box $\max(s,t)\le z\le\min(u,v)$ define

$$F(z)=D(s,z)D(t,z)-\sum_{w<z} F(w)D(w,z)^2.$$

Here $F(z)$ counts pairs of paths ending at $z$ whose first shared vertex is $z$. For all pairs ending at $z$ there is a first shared vertex $w$. The two continuations from $w$ to $z$ are arbitrary, proving the recurrence. Monotonicity gives a common order on shared vertices. For either assignment of the ends, exactly $\sum_z F(z)D(z,u)D(z,v)$ pairs intersect. The desired count, allowing either assignment, is therefore

$$L(s,t;u,v)=D(s,u)D(t,v)+D(s,v)D(t,u)-2\sum_z F(z)D(z,u)D(z,v).$$

Finally, for each admissible choice $E$ of the four straight edges let $L_\epsilon(E)$ be this count for color $\epsilon$, or zero for an unbalanced deletion. Then

$$M(a,b)=\sum_E L_0(E)L_1(E).$$

This expression uses only binomial coefficients and finite sums on block coordinates. It requires polynomially many arithmetic operations in the area for fixed four straight edges. There are $O((ab)^4)$ edge choices and at most $O((ab)^2)$ vertex pairs per color in the first-intersection calculation. For example on the $4\times4$ board the three orientation counts are $11,11,83$, giving $105$.

## Computing the larger squares

The path formula can be slow on large boards. A separate row transfer gives the numbers in the table. At each row it records the incoming occupied mask, which row parities have used their horizontal piece, and the number of vertical pieces already used. Each free cell is either matched horizontally to the next cell, or to one of its three neighbors in the following row. A distinct matching has a distinct sequence of these choices.

The mixed case has one horizontal edge on each row parity. If $c_r$ edges cross from row $r$ into row $r+1$, $w$ is the board width, and $h_r$ is the number of horizontal edges in row $r$, then $c_{-1}=0$ and $c_r=w-c_{r-1}-2h_r$. Consequently an even-indexed row sends $w$ or $w-2$ edges, and an odd-indexed row sends zero or two. Only masks with at most two occupied or at most two unoccupied cells survive at row boundaries. The last row must send zero. Counts are exact integers.

Run the standard-library Python checker with assertions enabled.

~~~sh
python check_diagonals.py --square 11 12 13
~~~

The checker compares the mixed counts from the Delannoy formula, row transfer and literal matching enumeration on eight small rectangles. It also compares the square coefficient against every available value for $2\le n\le10$ in the archived table. The three reported extensions use the row transfer plus the one-orientation formula. [Checker](check_diagonals.py)
