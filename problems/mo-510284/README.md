# MO 510284 · 不可约矩形的块数下界

给定一种多格骨牌，允许平移、旋转和镜像。一个可铺矩形是**不可约的**，如果它不包含由该骨牌可铺的更小正矩形（允许交换两边）。原问题问，对于任意 $n$，是否都能找到同一种骨牌的 $n$ 个不同不可约矩形。下面证明：**无论骨牌有多大，至多两个不可约矩形能用三块或更少的复制品铺成，而且上界 2 可以达到。** 因此寻找 $n\ge3$ 的构造时，至少 $n-2$ 个矩形需要四块或更多。任意 $n$ 的原问题仍开放。[源问题及已知例子](https://mathoverflow.net/questions/510284) · [站内目标](https://lefttosolve.com/p/mo-510284)

## A sharp bound for at most three copies

Write $u,v$ for the two side lengths of the tile's bounding box. Assign each of the four corner cells of the rectangle to a piece that covers it. With at most three pieces, a single piece covers two corner labels. Their horizontal or their vertical coordinates are the two extremes of the board along that axis. The piece consequently spans the entire board in that direction, and the board has a side of length $u$ or $v$. This argument applies to covers as well as tilings and also handles width-one boards by distinguishing the corner labels.

Two distinct containment-minimal rectangles cannot share a side length: rotate them to align that side and compare the other lengths. Thus at most one minimal rectangle can have side $u$, and at most one can have side $v$. When $u=v$, the upper bound improves to one. The Lean theorem `RectangleFrontier.at_most_two` proves the two-rectangle bound for the stronger case of arbitrary covers with these prescribed spans. It was checked with Lean 4.33.1 and Mathlib v4.33.1 using `lake env lean <path>/ThreeCopies.lean`. Its axiom audit returned only `propext`, `Classical.choice`, and `Quot.sound`. [Lean proof](ThreeCopies.lean)

For sharpness take two adjacent columns of heights $2s$ and $s$ with the same bottom edge, for any $s\ge2$. The tile has area $3s$. Two copies related by a half turn tile both $2\times3s$ and $3\times2s$: in the first rectangle the pieces meet end to end in each of two columns, and in the second they meet halfway up the middle column. Both rectangles have minimum possible area since a single copy is not rectangular. These are also the only containment-minimal rectangles for this tile. Any tileable rectangle in sorted dimensions $w\le h$ must have $w\ge2$ and $h\ge2s$. If $w\ge3$ it contains $3\times2s$. If $w=2$, its area is at least $6s$ and it contains $2\times3s$. The case $s=2$ is the six-cell example already in the question.

## A uniform bound for any fixed number of copies

Let $N_K$ be the number of distinct containment-minimal rectangles using at most $K$ copies of the particular tile. For $K\ge4$ put $t=\lfloor K/2\rfloor$. Then

$$N_K\le 2+\left\lfloor\frac{\binom{t+4}{4}-4}{2}\right\rfloor.$$

The bound is 7 for $K=4,5$ and 17 for $K=6,7$. Sharpness of this general bound is undetermined.

Remove the at most two exceptional rectangles having side $u$ or $v$. In any remaining tiling, no piece can touch both the top and bottom, or both the left and right: its span would then equal a board side. At least one of the top and bottom sides is therefore touched by at most $t$ tiles. That side must be touched by at least two pieces, since a single piece covering the whole side would span its width. For each contributing piece the number of boundary cells it provides is exactly the number of cells on one of the four extreme lines of the tile in its original orientation. These counts are fixed positive integers $d_1,\ldots,d_4$. This reasoning does not require the cells along an extreme line to be consecutive. As the pieces in a tiling are disjoint, the side length is their sum. The same argument on the left and right applies to the other dimension.

Hence both dimensions belong to the set of sums of between 2 and $t$ terms from $d_1,\ldots,d_4$, with repetition. The number of multiplicity vectors is $\binom{t+4}{4}-5$ after omitting the vector of sum zero and the four of sum one. Equal numerical sums can only reduce the size of the set. Distinct minimal rectangles use disjoint sets of side lengths and at most one is square. If $m$ rectangles remain, their dimensions consume at least $2m-1$ values. Rearranging and adding the exceptional rectangles gives the bound. This general argument is a written proof; the companion Lean file checks the low-order theorem.

The four known rectangles of the P2 heptomino illustrate why the distinction between tile count and the number of irreducible rectangles matters. The source comments already point out four examples for that tile. The catalogue also records numerous rectangles which are prime under *subdivision into tiled rectangles*, a different condition. [P2 table](https://polyominoes.org/data/7P2) · [Source discussion](https://mathoverflow.net/questions/510284)

[返回项目目录](../../README.md)
