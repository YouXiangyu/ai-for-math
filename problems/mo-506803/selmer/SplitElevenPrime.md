# A fixed-input fourth-descent test on the slope three family \(n=11P\)

Let \(P\) be a prime satisfying
\[
 P\equiv1\bmod8,\qquad (P/3)=(P/11)=(P/17)=1.
\]
Thus \(P\) splits completely in \(K=\mathbf Q(\sqrt{-1},\sqrt2,\sqrt3,\sqrt{11},\sqrt{17})\). Compute the following three Legendre symbols in \(\mathbf F_P\), with either choice of each square root:
\[
 \begin{split}
 s_1&=\left(\frac{(1+\sqrt{-17})(1+2\sqrt3)}{P}\right),\\
 s_2&=\left(\frac{\sqrt{-51}\,(6+\sqrt3)(17+7\sqrt{-17})}{P}\right),\\
 s_3&=\left(\frac{\sqrt{-22}\,(6+\sqrt2)}{P}\right).
 \end{split}
\]
For the original fibre at slope \(3\), any \(s_1=-1\) or \(s_2=-1\) proves the absence of a rational point on that fibre. The pattern \((+1,+1,-1)\) gives a rational point on the fibre and therefore a solution to the original equation with \(n=11P\). The positive conclusion uses [Colliot-Thélène and Skorobogatov, Corollary 1.3(i)](https://arxiv.org/pdf/2612.02859#page=6), which invokes the recent low-corank theorem cited there. The pattern \((+1,+1,+1)\) has five-dimensional fourth-descent radical and gives no first-point decision by this criterion. Each of the eight patterns has density \(1/256\) among all rational primes. This concerns the indicated slope and splitting progression.

Take \(E_n:Y^2=X(X+72n)(X+68n)\). The ordinary Selmer space on \(E_{11}\) has basis in its first two Kummer coordinates
\[
 F=(-51,3),\qquad T_1=(-22,2),\qquad T_0=(34,22).
\]
Here \(F\) represents the original target modulo rational root classes. The latter two entries are the rational root images at \(X=-72n,0\) for \(n=11\). The [verifier](verify_split_11p.py) computes the full base Selmer space among the \(32^2\) pairs of square classes supported on \(-1,2,3,11,17\). Its local test uses the abscissas \(-792\) at infinity, \(0,-792,5\) at two, \(-792,-750\) at three, and \(0,-792\) at eleven and seventeen. Their local images have the required orders \(2,8,4,4,4\). The base alternating Cassels pairing vanishes, since it factors through the quotient by the two root images, which has dimension one.

For \(11P\) the ordinary Selmer space has dimension five. The three displayed old classes span a complement to the two **new** root images. In fact the latter have independent valuations in their two coordinates at \(P\). After using them to remove the two valuation bits, all remaining candidates are from the old support. The old local tests are unchanged since \(P\) is square there. Every resulting basis class is trivial above \(P\) because it splits in \(K\). At all remaining good odd places the usual unramified conditions hold. The normalized target on this entire family is \(F\), since its representative \((-GK,HK)\) has classes \((-51,3)\) on slope three independently of \(n\).

For two Kummer pairs \((a,b),(c,d)\), abbreviate the cup by
\(\chi_a\cup\chi_d+\chi_b\cup\chi_c\). In order \((F,T_1),(F,T_0),(T_1,T_0)\), the three cups have the following exact expansions. In the table each \((h,j)\) denotes \(\chi_h\cup\chi_j\).

| Pair | Cup summands \((h,j)\) | Governing norm elements in the same order |
|---|---|---|
| \(F,T_1\) | \((-17,2),(3,-11)\) | \(1+\sqrt{-17},1+2\sqrt3\) |
| \(F,T_0\) | \((-51,51),(3,33),(-17,1122)\) | \(\sqrt{-51},6+\sqrt3,17+7\sqrt{-17}\) |
| \(T_1,T_0\) | \((-22,22),(2,34)\) | \(\sqrt{-22},6+\sqrt2\) |

The table follows by multiplying rational square classes in the two characters. For example one can always expand the cup as the sum of \((a,\ell c),(b,\ell d),(ab,\ell cd)\). Taking \(\ell=6,187\) gives the last two rows after dropping square factors and the trivial summand. In every column the element \(u+v\sqrt h\) has norm \(j\) times a rational square. Its norm can be checked directly, including \(1^2+17=2\cdot3^2\) and \(17^2+17\cdot7^2=1122\).

Use the explicit governing cochain construction in [FourthDescentFamily.md](FourthDescentFamily.md) and [Smith, Theorem 3.2](https://arxiv.org/pdf/1607.07860#page=13). A norm element gives the cochain for its cup, up to transposing the two factors with the usual coboundary, and cup addition multiplies the corresponding central signs over \(K\). All the radicals are unramified outside \(2,3,11,17,\infty\), as follows directly from their displayed norms. Each conjugate gives the same nonzero Legendre sign at \(P\) since \(j\) is a square there. The comparing twists are \(1,P\) of \(E_{11}\), and a degree-one ideal over the split prime \(P\) provides the required ideal norm. The old pairing is zero. Hence the new normalized pairing bits are precisely the indicators \(s_i=-1\). Its first row detects the obstruction to rationality of \(F\). For \((+1,+1,-1)\) its radical is exactly the line spanned by \(F\). After restoring the two new root classes the full radical has dimension three, as required for the cited positive conclusion. The resulting rational quartic point has \(D\ne0\) by positivity over the reals.

Finally the three antisymmetrized cup tensors are independent on the five independent characters of \(K\), as checked by direct binary row reduction in the verifier. For arbitrary lifts of automorphisms of \(K/\mathbf Q\) to the compositum of the governing fields, their commutators evaluate these antisymmetrized tensors. Thus all eight central sign patterns occur over \(K\). The compositum has degree exactly eight over \(K\), since after base change to \(K\) only the three indicated products of radicals are needed. Centrality and Chebotarev give each sign triple density \(1/(32\cdot8)\). In particular finite rational congruences specifying only complete splitting in \(K\) cannot decide the first row.

The least prime with the sufficient positive pattern is \(5449\), giving \(n=59939\). At \(185233\) the same signs give \(n=2037563\), in agreement with the independent calculation on the fixed original curve in [CumulativeArtin.md](CumulativeArtin.md). The least prime with the undetermined pattern is \(4657\). No multiplier or benchmark point is needed to run this test on a specified prime \(P\).
