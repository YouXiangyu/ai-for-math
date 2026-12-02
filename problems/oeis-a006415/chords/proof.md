# A chord proof of Irvine’s formula for OEIS A006415

**Theorem.** For each integer \(n\ge0\), let \(A_n\) count rooted, nonseparable oriented toroidal maps with \(n+1\) vertices and \(n+3\) edges and with a distinguished spanning tree. Then

\[
\sum_{n\ge0}A_n x^n
=\frac{4+64x+160x^2+92x^3+10x^4}{(1-x)^{10}},
\qquad
A_n=\sum_{i=0}^5 c_i\binom{n+4}{4+i},
\quad (c_0,\dots,c_5)=(4,84,456,996,950,330).
\]

All series are formal power series. Every step of the enumeration below can be verified by hand. The computation at the end checks the combinatorial correspondence on individual objects.

## 1. From maps to colored chords

A map has a finite set \(H\) of darts, a vertex rotation \(r\), and a fixed-point-free pairing \(a\). Products are composed right to left. The orbits under \(r,a\) express graph connectivity, and cycles of \(r\) and \(ra\) count vertices and faces. A Walsh–Lehman split exchanges the successors of two distinct darts \(u,v\) at a single vertex, producing \(r'=r(u\,v)\). It witnesses separability exactly when the new map disconnects. The root is a dart, and isomorphisms preserve cyclic order. These are precisely the conventions used by \(\mathtt{MapData.Valid}\). On a finite permutation the powers visit the whole cycle, so exactly its smallest element contributes to \(\mathtt{cycles}\). A pairing-stable dart set of size \(2n\) gives \(n\) edges; if it connects the \(n+1\) vertex cycles it is a spanning tree. Forward rotation suffices for connectivity because the rotation cycles are finite. [Walsh and Lehman, *Counting rooted maps by genus III*, 1975](https://doi.org/10.1016/0095-8956%2875%2990050-7) · [OEIS entry and conjecture](https://oeis.org/A006415/internal)

Color the tree edges blue and the other three edges red. Let \(b\) swap the ends of every blue edge and fix the red darts, and let \(d\) do the reverse, so \(a=bd=db\). Trace the boundary of a thickening of the spanning tree in the oriented surface. The tree thickens to a disk: start with a vertex disk and attach the remaining vertices by their parent edges. Each step attaches a strip and a fresh disk and leaves a disk. At a blue dart the walk crosses the edge and takes the next dart in vertex rotation; at a red dart it just takes the next dart. Thus \(c=rb\) is one cycle through all of \(H\). The two traversals of one tree edge enclose the excursion through the branch on its far side, so the blue chords in this order have no crossing. The six red ends may be paired arbitrarily.

Conversely put the dart positions on an oriented circle and take its successor \(c\). Supply a noncrossing blue matching on \(2n\) positions, and an arbitrary matching on the remaining six. Define \(a=bd\) and \(r=cb\). The blue chords drawn across the disk cut it into \(n+1\) regions, adding one region at each cut. The boundary walk of a region at a blue endpoint travels along the incident chord then takes the next boundary arc, and at a red endpoint takes the next boundary arc directly. Index each boundary arc by the dart at which it ends. From arrival at dart \(x\), the next arrival is at \(c(b(x))\). Thus these regions are the \(r\)-cycles. Blue chords connect adjacent regions, so their \(n\) edges form the spanning tree dual to the dissection. In particular the map is connected. The inverse recovers the original rotation from \(c,b\), and the contour of the recovered map is \(rb=c\). This is also the spanning-tree case of the code-shuffle bijection of Bernardi and Chapuy. [Proposition 3.5 and the plane-tree code criterion, pp. 9–10](https://arxiv.org/pdf/1001.1592#page=10)

Since \(ra=cd\), its cycles are obtained by moving from a red dart to the successor of its red partner and continuing through any blue positions. Every cycle meets a red position: on blue positions \(cd\) advances to the next position and there are six red positions. Deleting the blue positions from its cycles therefore gives the cycles of \(c_6d_6\) on the six red positions in their inherited cyclic order. Here \(c_6\) is their successor and \(d_6\) is their red matching. Euler's formula gives genus one precisely when this permutation has two cycles.

Root the diagram at its first dart. Reading successively along \(c\) gives a canonical indexing \(0,\ldots,2n+5\). Conversely every labelling onto the original dart set that sends position 0 to dart 0 gives a labelled triple, and the pair consisting of its canonically indexed diagram and its order of labels is recoverable from that triple. There are exactly \((2n+5)!\) such labellings per diagram. This accounts for the factorial division in \(\mathtt{mapCount}\), even when an unrooted object has rotations.

## 2. Nonseparability is connectivity of the chord crossing graph

Two chords cross if and only if their ends alternate around the contour. We first show that a separating vertex split exists if and only if some nonempty proper cyclic interval of darts is closed under \(a\).

For a split at \(u,v\), put \(p=b(u),q=b(v)\). The two cycles of
\[
c'=r'b=c(p\,q)
\]
are the two nonempty cyclic intervals cut immediately after \(p,q\). For any subset of darts invariant under \(a\), invariance under \(b\) follows because \(b\) either fixes a dart or takes its \(a\)-partner. Thus on such subsets invariance under \(r'\) is equivalent to invariance under \(c'=r'b\). A disconnected split yields a nonempty proper component invariant under \(a,c'\); it must consist of exactly one of the two \(c'\)-cycles.

Conversely cut out any nonempty proper interval closed under \(a\). Its complement is closed as well. Exchange the two successors at its cuts, and put \(r'=c'b=r(b(p)\,b(q))\). The two intervals are \(a,c'\)-invariant and hence \(a,r'\)-invariant. This disconnects the map. The swapped darts must be on the same original vertex: exchanging the successors of darts on distinct \(r\)-cycles joins those two vertex cycles, which only identifies two vertices in the original connected graph and leaves it connected. The swap is consequently one of the allowed Walsh–Lehman splits. The proof does not require any lower bound on vertex valencies.

An \(a\)-closed nonempty proper interval partitions the chords into two nonempty groups with no crossing between them. Conversely, if the crossing graph is disconnected, choose one connected component \(K\). The two open arcs cut off by a chord outside \(K\) must put *all* endpoints from \(K\) on one side. Indeed each chord of \(K\) lies wholly on one side, and two such chords on opposite sides cannot cross, contradicting connectivity if both sides occurred. Hence the outside chord’s ends occur in the same gap between consecutive endpoints of \(K\). At least one such gap is nonempty, and every dart in this gap has its partner in it. It is a proper closed interval. This proves the asserted equivalence for arbitrary colors, including maps with loops or bridges and the empty-tree case \(n=0\).

## 3. Classifying the three red chords

For three red chords there are \(5\cdot3\cdot1=15\) matchings. The five noncrossing red matchings give four cycles of \(c_6d_6\) by the disk-region argument above. Every crossing matching gives fewer than four cycles. To see this, start from the single cycle \(c_6\) and multiply first by the transpositions of two crossing chords. The first splits the cycle; the two ends of the second then lie on opposite cycles, so it merges them again. The last transposition splits the resulting one cycle into two. The noncrossing count of five also follows by pairing the first point to the second, fourth or sixth: the three cases give \(2,1,2\) possibilities. Thus exactly ten red matchings belong to the torus.

Of these ten, a disconnected red crossing graph consists of a crossing pair and an isolated chord. Its ends must be in the same gap among the four ends of the crossing pair, hence adjacent in red order. Conversely, choosing one of the six adjacent pairs as the isolated chord forces the other four ends into their unique crossing pairing. This gives six matchings; the remaining four have connected red crossing graph.

Temporarily distinguish a red dart as root. The six red positions, starting at the root, now index six gaps cyclically. A blue chord within one gap cannot cross any red chord and cannot cross any blue chord. Thus in a connected diagram it must join *distinct* gaps. Project its two gaps onto the vertices of a convex hexagon. Distinct types of blue chords can coexist if and only if their hexagon edges have disjoint interiors (shared endpoints are allowed). A type may occur any positive number of times. In fact the noncrossing realization is unique for any support and multiplicities: at each gap the endpoints are ordered in reverse order of their destination gaps as seen clockwise from that gap, since two arcs with opposite order would alternate. For a group with the same destination the two groups must be matched in reverse order for the same reason. These rules suffice because the only remaining possible crossings would have four distinct gaps, precisely the excluded crossing polygon edges. A chord using the same two gaps as another is a second parallel copy, not an extra ordering choice. The formal weight of a present type is therefore \(y=x+x^2+\cdots=x/(1-x)\).

When the red crossing graph is connected, every pair of distinct gaps defines a blue chord crossing a red one. Otherwise the two arcs cut by that blue chord would partition the red ends into two nonempty chord-closed groups (both arcs contain a red end), contradicting red connectivity. Thus *every* noncrossing support is allowed in these four matchings.

In a disconnected red matching, let \(g\) denote the gap between the adjacent isolated red ends and name the other five gaps successively \(g+1,\ldots,g+5\) modulo six. A blue chord connects the isolated red chord to the crossing pair exactly when it goes from \(g\) to \(g+2,g+3\), or \(g+4\). Indeed the arcs from \(g\) to one of its two neighbors traverse only an isolated red end on the shorter side. For the other three gaps, the red ends of the crossing pair appear, in order, as \(A,B,A,B\); the traversal includes respectively one, two, or three of those ends, splitting at least one pair. Blue chords never cross one another, so some blue chord of these three types must occur to connect the two red components.

This condition also suffices. Among distinct gap pairs the *only* blue type crossing no red chord is \(\{g-1,g+1\}\). A blue chord missing all reds cuts the red ends into two nonempty blocks, because its gaps are distinct. Both blocks are closed under the red matching. Chords in different blocks cannot cross, so one block consists of the isolated chord and the other contains the entire crossing pair. The cuts bounding the block of isolated red ends are exactly \(g-1,g+1\), independently of the number of blue ends in those gaps. For example, if \(g=0\), the only type with no red crossing is \(\{5,1\}\). This forbidden hexagon diagonal crosses every one of the three diagonals just identified. Once a diagonal from \(g\) to a nonneighbor is present, every other allowed blue chord meets some red component and the entire crossing graph is connected.

## 4. Counting supports and restoring the root

Let \(D_m(y)\) count sets of noncrossing **diagonals** of a convex \(m\)-gon, with weight \(y\) per diagonal. A pentagon has five diagonals and five triangulations, so \(D_5=1+5y+5y^2\). A hexagon has six short diagonals and three long ones. Each short diagonal is compatible with five other diagonals in the remaining pentagon. Each long diagonal bounds two quadrilaterals and is compatible with four others. There are consequently \((6\cdot5+3\cdot4)/2=21\) compatible pairs. A set of three is a triangulation. Splitting at the triangle on a fixed side gives \(5+2+2+5=14\) such triangulations (a triangle, quadrilateral, and pentagon have respectively \(1,2,5\)). Therefore \(D_6=1+9y+21y^2+14y^3\).

The six polygon sides are independently optional, giving \((1+y)^6\). For a fixed gap \(g\), diagonal sets that avoid the three diagonals incident with \(g\) are exactly the pentagon diagonal sets on the other five vertices together with the optional diagonal \(\{g-1,g+1\}\), now a side of that pentagon. Their polynomial is \((1+y)D_5\).

If \(R_n\) counts diagrams with a specified red root, the four connected and six disconnected red matchings give
\[
\begin{aligned}
R(x)&=\sum_{n\ge0}R_nx^n\\
&=(1+y)^6\bigl(4D_6+6(D_6-(1+y)D_5)\bigr)\\
&=(1+y)^6(4+54y+150y^2+110y^3)\\
&=\frac{4+42x+54x^2+10x^3}{(1-x)^9}.
\end{aligned}
\]
To restore an arbitrary root, doubly mark a red dart and an arbitrary dart; the marks may coincide. Each arbitrary-rooted object has six choices for the red mark; each red-rooted object has \(2n+6\) choices for the arbitrary mark. Both counts are exact since fixing any dart fixes the full contour under an automorphism. Hence \(6A_n=(2n+6)R_n\), giving \(A(x)=R(x)+xR'(x)/3\) and the numerator in the theorem. For \(n=0\) this gives \(A_0=R_0=4\).

Finally, writing \(i=0,\ldots,5\) and using \(\binom{n+4}{4+i}=0\) for \(n<i\), the generating function of this binomial is \(x^i/(1-x)^{5+i}\). Multiplication by \((1-x)^{10}\) changes the generating function of Irvine's six terms into
\[
\sum_{i=0}^5 c_i x^i(1-x)^{5-i}=4+64x+160x^2+92x^3+10x^4 .
\]
Equality of formal power series proves all coefficients, including the small \(n\) at which terms vanish.

## Reproducible object checks and scope

Run \(\mathtt{python\ -B\ check\_chords.py}\) in this directory; only the Python standard library is needed. The script independently reconstructs the original vertex rotations, tests every allowed vertex split until it finds a witness or exhausts the list, and compares the result with crossing-graph connectivity on every planar-tree shuffle through \(n=3\), including rejected diagrams of every genus. For \(n\le2\) it checks the **entire set** of separating splits against the closed intervals. For every accepted red-rooted object it checks uniqueness of the red matching and the multiset of gap pairs. Separately, it tests all \(2^{15}\) polygon supports against the ten toroidal red matchings, using crossing tests.

| \(n\) | All colored diagrams | Genus one | Nonseparable genus one \(A_n\) | Red-rooted \(R_n\) | Full separating-set comparisons |
|---:|---:|---:|---:|---:|---:|
|0|15|10|4|4|15|
|1|420|280|104|78|420|
|2|6,300|4,200|1,020|612|6,300|
|3|69,300|46,200|6,092|3,046|0|

The project already contained an all-size mathematical argument using subdivision of finitely many cores. This proof independently derives the same count through colored chord diagrams and polygon diagonals. The project file \(\mathtt{MapCount.lean}\) defines the dart count and proves the algebra of the core enumeration. The [end-to-end Lean proof](Irvine.lean) establishes both `A006415.irvine_conjecture` and `A006415.mapCount_formula` without additional hypotheses. [Root normalization](Canonical.lean) identifies genuine red-rooted map classes with canonically numbered pairs of colored darts. The [expansion](ForwardMap.lean) and [recovery](ReverseMap.lean) injections give equal finite cardinalities, and the [six-slot count](WeightedSupports.lean) evaluates them at every size. [Replay the kernel and axiom checks](verify_lean.py) with the command in the [project README](../README.md). The relevant published code-shuffle theorem is identified above. OEIS attributes the conjectured formula to Sean A. Irvine, April 2017. Walsh and Lehman studied this enumeration in 1975, and priority for the explicit specialization is undetermined.
