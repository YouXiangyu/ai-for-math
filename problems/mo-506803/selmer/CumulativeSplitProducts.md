# A cumulative Artin test for a prescribed coefficient with arbitrarily many prime factors

Let \(d=P_1\cdots P_r\) be a nonempty squarefree product of primes split completely in
\[
 K=\mathbf Q(\sqrt{-1},\sqrt2,\sqrt3,\sqrt{11},\sqrt{17}).
\]
Equivalently each \(P_i\) is \(1\bmod 8\) and a quadratic residue modulo \(3,11,17\). We consider the original surface at \(n=11d\) and its fibre of slope three. For each \(P_i\) compute the three explicit signs \(s_1,s_2,s_3\) from [the single-prime calculation](SplitElevenPrime.md). Write \(\varepsilon_j(d)=\prod_i s_j(P_i)\). Form a graph with vertices \(P_i\) and edges \(P_iP_j\) when \((P_j/P_i)=-1\). Quadratic reciprocity makes this definition symmetric.

**Fixed-input criterion.** Either \(\varepsilon_1(d)=-1\) or \(\varepsilon_2(d)=-1\) precludes a rational point on the indicated fibre, for every graph. If the graph has an odd number of spanning trees and
\[
 (\varepsilon_1(d),\varepsilon_2(d),\varepsilon_3(d))=(+1,+1,-1),
\]
then the original \(X_{11d}\) has a rational point on this fibre. A single vertex has one spanning tree. The positive conclusion uses [Colliot-Thélène and Skorobogatov, Corollary 1.3(i)](https://arxiv.org/pdf/2612.02859#page=6), including the low-corank theorem cited there. Clearing denominators gives the required integer point with nonzero last coordinate. None of the \(P_i\) has to satisfy the sufficient positive test individually.

## Ordinary descent

Let \(\lambda_{ij}\) be the edge bit and \(L\) the graph Laplacian over \(\mathbf F_2\), with off-diagonal entries \(\lambda_{ij}\) and diagonal entries \(\sum_{j\ne i}\lambda_{ij}\). Let \(t=\dim\ker L\). Write
\[
 E_n:\ Y^2=X(X+72n)(X+68n),\quad
 W=\langle F=(-51,3),T_1=(-22,2),T_0=(34,22)\rangle.
\]
This \(W\) is the full Selmer group at \(n=11\), as checked in the companion note.

Every global candidate for the new Selmer group is uniquely an old supported pair \(w\) times
\((\prod_i P_i^{u_i},\prod_i P_i^{v_i})\), where each exponent is zero or one. The local tests at infinity and \(2,3,11,17\) are the old tests on \(w\), since every \(P_i\) is locally square there. Thus \(w\in W\), and \(w\) is then locally trivial at every \(P_i\). At \(P_i\) the two new rational root images are
\[
 T_1'=(-22d,2)\sim(d,1),\qquad T_0'=(34,22d)\sim(1,d).
\]
Their independent valuation pairs make them a basis of the full local Kummer image of order four. For the first coordinate the condition is
\(\sum_{j\ne i}\lambda_{ij}u_j=u_i\sum_{j\ne i}\lambda_{ij}\); the second is the same equation in \(v\). All other odd primes are good and unramified. Consequently
\[
 \operatorname{Sel}_2(E_{11d})=
 W\ \oplus\
 \{(\prod P_i^{u_i},1):u\in\ker L\}\ \oplus\
 \{(1,\prod P_i^{v_i}):v\in\ker L\},
 \qquad \dim=3+2t .
\]
The constant vector is always in \(\ker L\). By the matrix-tree theorem, \(t=1\) exactly when the number of spanning trees is odd. In that case \(W\) is a complement to the two new rational root images, which remove the two constant valuation vectors.

## Variation of all three old pairings

For each ordered pair among \(F,T_1,T_0\), use [Smith, Theorem 3.2](https://arxiv.org/pdf/1607.07860#page=13) to compare the twists \(1,d\) of \(E_{11}\). Both fixed classes are Selmer elements on both curves. The twist is a square on the old bad support, and every prime dividing \(d\) splits completely in the minimal field trivializing the pair. One degree-one prime ideal above each \(P_i\) gives the required product ideal of norm \((d)\). For the explicit central governing fields of the companion note the combined Artin symbol is the product of the individual prime signs. The old pairing on \(W\) is zero. Thus the three entries of the new pairing **restricted to \(W\)** are the negative indicators of \((\varepsilon_1,\varepsilon_2,\varepsilon_3)\), in the order \((F,T_1),(F,T_0),(T_1,T_0)\).

The normalized original target is always \(F\) modulo new root images. A nonzero entry of its first row therefore excludes a rational point without any rank theorem or graph assumption. If \(t=1\) and the signs have the claimed positive pattern, the radical on \(W\) is exactly \(\langle F\rangle\). Adding the two new root images gives radical dimension three. The cited low-corank result implies that this radical is the rational Kummer image. For \(t=1\) and three positive signs the full radical instead has dimension five. When \(t>1\), a zero first row on \(W\) does not settle pairing against the additional valuation classes.

## Examples with no soluble proper subproduct on this fibre

Take \(d=433\cdot1753\cdot6073\). Their signs are, in order,
\[
 (+,-,+),\qquad(-,+,+),\qquad(-,-,-).
\]
The only edges are \(433\text{--}1753\) and \(1753\text{--}6073\). Thus the required point exists at \(n=50\,706\,750\,347\). For each of the six nonempty proper subproducts \(e\mid d\), one of \(\varepsilon_1(e),\varepsilon_2(e)\) is negative. All six fibres at \(11e\) are therefore locally soluble and have no rational point on this slope. Their full surfaces can have points on other slopes. A smaller two-prime example is \(n=11\cdot433\cdot2473=11\,778\,899\). The two signs \((+,-,+),(+,-,-)\) multiply to \((+,+,-)\) and the graph has its one edge. A four-prime example is \(11\cdot433\cdot577\cdot2161\cdot5857=34\,784\,549\,697\,227\); its graph is a star centered at \(5857\).

The [verifier](verify_cumulative_split.py) checks the symbols and every listed graph. Independently of the graph formula it reconstructs the full ordinary Selmer space from the local Kummer image matrices at every bad place for the examples, including the six proper subproducts. In the disconnected example \(d=433\cdot577\), it gives \(t=2\), ordinary dimension seven, and a nonzero entry in the first row on \(W\).

There is also an independent Cassels tangent check on the original curves which does not use the governing-field prediction. The verifier takes primitive tangents through the rational conic points listed in its function `direct_tangents`, lifts local points on the first covering in each pair, and tests the resulting Hilbert symbols. For \((F,T_1),(F,T_0),(T_1,T_0)\), respectively, the exact sets of negative local contributions are as follows. An empty set gives a positive product.

| Coefficient \(n\) | First pair | Second pair | Third pair |
|---|---|---|---|
| \(4763=11\cdot433\) | \(11,17\) | \(11\) | \(2,17\) |
| \(27203=11\cdot2473\) | \(2,3\) | \(17\) | \(11\) |
| \(11\,778\,899\) | \(\varnothing\) | \(11,17\) | \(2,11,17\) |
| \(50\,706\,750\,347\) | \(2,11\) | \(2,17\) | \(11\) |

Thus the two larger cases both give the normalized alternating form with bits \((0,0,1)\) by direct descent. The tangent calculation itself does not use an unknown rational quartic point or the rank theorem.

## Further prime choices after a fixed prefix

For any fixed nonempty prefix \(P_1,\ldots,P_r\) satisfying the splitting condition, a positive density of new primes \(P\) makes the enlarged coefficient meet the sufficient positive criterion. No assumption on the old graph or on the old cumulative signs is required.

Indeed let \(z\in\mathbf F_2^r\) be the edge vector from the new prime. Deleting its row and column from the enlarged Laplacian gives \(L+\operatorname{diag}(z)\). Its determinant is a multilinear polynomial with coefficient one on \(z_1\cdots z_r\), so it is nonzero for some \(z\in\mathbf F_2^r\). Prescribe these edges and the three signs at \(P\) that make the new cumulative signs \((+,+,-)\). The fixed governing compositum in the companion note is unramified at each old \(P_i\). It is disjoint from \(\mathbf Q(\sqrt{P_1},\ldots,\sqrt{P_r})\) since every nontrivial quadratic subfield of the latter is ramified at one of the \(P_i\). Chebotarev therefore supplies the selected central governing element and the specified edge vector simultaneously, with prime density \(1/(256\cdot2^r)\) for this one vector. The same argument realizes any predetermined finite graph and any sequence of individual triples by choosing the primes successively.

In particular for any \(r\ge2\) one can take a tree and choose each individual first-row pair of bits nonzero while their sum is zero. For even \(r\) take the same nonzero pair at all vertices. For odd \(r\ge3\) take the three distinct nonzero pairs and supplement with equal pairs. Give just one vertex a negative third sign. This produces original rational points at coefficients with unbounded \(\omega(n)\) although every singleton factor gives a nonrational fibre at \(11P_i\). The extension assertion supplies no deletion rule for the starting coefficient, and the fixed-input criterion does not address arbitrary squarefree \(n\).
