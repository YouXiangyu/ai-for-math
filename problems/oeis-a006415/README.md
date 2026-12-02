# OEIS A006415 · 环面上的树根地图

**结论：对每个自然数 $n$（含 $0$），原始地图计数等于 Irvine 的六项二项式公式。** [最终 Lean 定理](chords/Irvine.lean) · [完整数学证明](chords/proof.md)

Sean A. Irvine 在 2017 年猜测了一个计数通式。对象是在定向环面上有 $n+1$ 个顶点、$n+3$ 条边的非可分胞腔地图，带一个有向根半边和一棵生成树。将所有二度顶点压缩后，剩下的地图最多只有四个顶点。下面用这个事实和一个有限枚举，对所有 $n\ge0$ 推导通式。与 OEIS 公开的十个初值一致，第十一个值为 **8,473,322**。[OEIS 提问及数据](https://oeis.org/A006415) · [Walsh 与 Lehman 的地图定义](https://doi.org/10.1016/0095-8956(75)90050-7)

运行 `python check_maps.py` 可从头枚举，无第三方依赖。`MapCount.lean` 给出独立于猜想公式的 Lean 计数定义，并验证最后的二项式恒等式。下文提供从地图到核心的组合证明；这条核心分解路线的组合部分见下文。完成端到端 Lean 核验采用的是下一节的独立弦图路线。

## 用六个红端点证明全体 $n$ 的公式

本次推导从原定义出发，独立证明 Irvine 的公式对每个 $n\ge0$ 成立。沿指定生成树的边界走一圈，把相遇的半边依次写在圆周上。树有 $n$ 条边，而地图有 $n+3$ 条边，因此总有三条树外边。给这三条边涂红色，它们的六个端点分出六段；树边画成互不交叉的蓝弦。圆周顺序和弦的配对可以恢复原地图，连自环也能恢复。

六个红端点有 15 种配对，其中 10 种给出环面。把每条弦看成一个点，两弦交叉就连线。下文证明，这个图连通当且仅当原地图无法通过分裂一个顶点而断开。于是只需数六段之间哪些蓝弦类型能同时出现。每个出现的类型可重复任意正次数，故对所有 $n$ 只需分类一次。改回原题指定的根后，得到

$$
\sum_{n\ge0}a(n)x^n=\frac{4+64x+160x^2+92x^3+10x^4}{(1-x)^{10}}.
$$

例如 $n=0$ 时树没有边，六个端点的配对中恰有 4 种满足条件。$n=1$ 时只有一条蓝弦：4 种连通的红配对各容许 15 种蓝弦，另外 6 种红配对各容许 3 种，总共 $4\cdot15+6\cdot3=78$ 种红根图。将根改为任意半边，得到 $78\times 8/6=104$ 种，与生成函数的一次项一致。对一般的 $n$，将右端展开为二项式就得到 [OEIS 所列的六项表达式](https://oeis.org/A006415)。完整证明给出了正反构造、对称对象的计数和有限分类。[弦图证明](chords/proof.md) · [逐个对象的独立检验](chords/check_chords.py)

独立计数题面与可直接检查的 `OMA.solution` 已打包为[两个上游格式文件](https://github.com/YouXiangyu/open-math-agents/commit/b1504004c088349a0013a32618f2cfb4e06c346b)，两者分别通过题面和证明格式检查，解答的公理检查只列出标准三项。[Left to Solve 题面评审](https://github.com/lefttosolve2/open-math-agents/pull/103615#issuecomment-7330374519)记录维护者的处理进度。

### 复核这条证明

在项目目录运行 `python -B chords/check_chords.py`。它对 $0\le n\le3$ 的 76,035 个彩色弦图逐个还原顶点轮换、计算面数、实测分裂，并与弦交叉图的判据比较。另一次独立检查枚举六边形 15 种弦类型的全部支持，验证有限分类。任意正重数的生成函数负责覆盖更大的 $n$。

使用 Lean 4.33.1 和已构建的 Mathlib（提交 `0df444a360eaa60ab8c11dca51a86af692955474`）可运行以下命令。把路径换成本机的 formal-conjectures 检出；需要指定编译器时追加 `--lean` 和可执行文件路径。脚本按依赖顺序逐个编译并检查列出的定理所用公理。

```text
python -B chords/verify_lean.py --fc /path/to/formal-conjectures
```

[原地图的根与重标号](chords/RootLabels.lean) 和[非可分性的弦交叉图判据](chords/Intervals.lean)已形式化。[六端点几何模型](chords/WeightedSupports.lean)从其对象的基数推出对任意 $n$ 的系数公式。[正向单射](chords/ForwardMap.lean)将几何支撑展开成有效地图，[反向单射](chords/ReverseMap.lean)从真实地图读回配对和重数。两个有限集合的基数因而相等。[最终定理](chords/Irvine.lean)在本轮之前就已固定的独立定义上证明 `∀ n : ℕ, A006415.mapCount n = A006415.irvine n`，并给出右侧展开为六项的 `mapCount_formula`。两条终定理的公理审计均仅列出 `propext`、`Classical.choice` 和 `Quot.sound`。[干净环境重编与公理检查记录](chords/verification.txt)

## Counting all sizes by subdivision

We count connected cellular maps up to orientation-preserving equivalence. A root is a distinguished dart, and a tree-rooted map additionally has a distinguished spanning tree. We use the surface definition of separability of Walsh and Lehman. A vertex split divides its cyclically ordered darts into two nonempty consecutive intervals. A map is separable if such a split disconnects the graph. In positive genus this definition matters even for a one-vertex map with loops. Euler's formula gives two faces for the maps in this sequence. [Walsh and Lehman, 1975](https://doi.org/10.1016/0095-8956(75)90050-7)

**1. Core maps.** Since $E-V=2$, the graph cannot be a cycle. A bridge in such a map yields a separating vertex split: isolate the bridge dart at an endpoint incident to another edge. In particular, a nonseparable map of this size has no leaves. Suppress the maximal paths of degree-two vertices, retaining the cyclic order of darts at every remaining vertex. The result is unique up to map isomorphism, and the embedding and face count are preserved. A path may return to its initial vertex, giving a loop in the core.

Every core vertex has degree at least three. Writing $v$ and $e$ for the core sizes, $e=v+2$ and $3v\le 2e$, so $1\le v\le4$. Conversely, replacing each core edge by a path of positive length recovers exactly this family. Vertex splits at the original vertices commute with subdivision. A split at a new degree-two vertex disconnects the graph only if its core edge was a bridge. Thus subdivision preserves nonseparability in both directions for these cores.

**2. Trees and roots.** Fix an unlabelled core $K$ and give its edges lengths $\ell_f\ge1$ summing to $M=n+3$. In a spanning tree of the subdivision, at most one edge may be deleted from each subdivided path; two deletions disconnect the vertices between them. The paths with no deletion form a spanning tree of $K$. Conversely, for a chosen core spanning tree, omit one of the $\ell_f$ positions on every non-tree path. There are exactly $e-v+1=3$ such paths, including any core loops. This construction is reversible.

Summing over lengths for any fixed core tree gives

$$
[z^M]\left(\frac z{1-z}\right)^{e-3}
       \left(\frac z{(1-z)^2}\right)^3
=\binom{M+2}{e+2}=\binom{n+5}{v+4}.
$$

Zero binomial coefficients take care of lengths too short to realize the core. Each subdivision has $2M$ choices of root dart. The automorphism group of $K$ permutes length assignments, tree choices, missing-edge positions and root darts. This action is free on the decorated rooted objects: fixing one dart in a connected oriented map fixes every dart by rotation and edge reversal. Its orbits classify the rooted decorated maps. Hence the contribution of $K$ is

$$2(n+3)\,\frac{\tau(K)}{|\mathrm{Aut}(K)|}\binom{n+5}{v+4},$$

where $\tau(K)$ counts its spanning trees, including the empty tree when $v=1$.

**3. A finite census.** For each feasible degree multiset, fix a permutation $r$ giving one cycle per vertex on consecutive dart labels. Enumerate all pairings $a$ of the darts. Keep precisely those for which the permutations act transitively, $r a$ has two cycles, and swapping the two successors at any pair of darts in one vertex cycle leaves a connected map. These tests express connectedness, torus genus, and the vertex-split definition above. For each surviving pairing count all connected subsets of $v-1$ edges. Parallel edges remain distinct.

| Vertex degrees | Pairings tested | Valid pairings | Sum of tree counts | Order of centralizer of $r$ |
| --- | ---: | ---: | ---: | ---: |
| 6 | 15 | 4 | 4 | 6 |
| 3, 5 | 105 | 30 | 90 | 15 |
| 4, 4 | 105 | 28 | 96 | 32 |
| 3, 3, 4 | 945 | 252 | 1,800 | 72 |
| 3, 3, 3, 3 | 10,395 | 2,592 | 35,640 | 1,944 |

For $m_d$ vertices of degree $d$, the centralizer of $r$ has order $\prod_d d^{m_d}m_d!$. It accounts for independent cyclic changes of initial dart and permutations of equal-degree vertices. Orbit–stabilizer therefore converts the last two columns into the total of $\tau(K)/|\mathrm{Aut}(K)|$. Grouped by $v=1,2,3,4$, the four weights are $2/3,9,25,55/3$. This census is independent of Irvine's proposed coefficients. [Enumeration code](check_maps.py)

As a separate check of the subdivision step, the script enumerates the original maps directly at $n=0,1,2,3$. Here the fixed vertex cycles may have degree two, and the calculation does not call the subdivision formula. It returns 4, 104, 1,020 and 6,092. Taken with the shape of the formula in step 2, these four counts already determine the four weights: at $n=v-1$, the coefficient $\binom{n+5}{v+4}$ is one, and every higher-vertex term is zero.

**4. Identity.** Set $C_j=\binom{n+5}{j}$. The preceding steps give the count

$$2(n+3)\left(\tfrac23 C_5+9 C_6+25 C_7+\tfrac{55}3 C_8\right).$$

Irvine's expression is $\sum_{i=0}^{5}c_i\binom{n+4}{4+i}$, with $c=(4,84,456,996,950,330)$. Both expressions are polynomials in $n$ of degree at most nine. Their equality at $n=0,\ldots,9$, checked with exact arithmetic after computing the core weights, proves the identity for every $n\ge0$. Alternatively, Pascal's identity and $(N+1)\binom{N}{k}=(k+1)\binom{N+1}{k+1}$ prove the same equality symbolically. [Lean statement and algebra](MapCount.lean)

The underlying counting problem and its early values go back to the work cited by OEIS. The argument here independently derives the particular formula in the entry. Publication priority and external review are undetermined.

[返回项目目录](../../README.md)
