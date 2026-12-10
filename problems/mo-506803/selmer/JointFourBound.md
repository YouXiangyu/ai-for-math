# Four actual local failures and an absolute Selmer bound on the same slopes

**Theorem.** For every positive squarefree \(n\) prime to \(290\), and every prescribed finite set of places, there are infinitely many smooth rational Nakao slopes with the following simultaneous properties. The distinguished covering is locally soluble at every prescribed place and at every place outside the \(H\) group. At most four other places fail. On **each of these same slopes**, the Jacobian has
\[
                         \dim_{\mathbf F_2}\operatorname{Sel}_2\le20\,200\,010 .
\]
This is an absolute bound independent of \(n\), the number of its prime factors and the prescribed finite set. An actual first point for an arbitrary fixed \(n\) does not follow.

We retain the two successive relative-norm lines, del Pezzo weak approximation and irreducible final octic from [UniversalFour.md](../descent/UniversalFour.md). Write
\(\Psi=ab(a+b)(a-b)HKG\), of degree ten in the original base variables. Saying a slope has \(\Psi\) a unit at \(p\) means it is evaluated at a primitive local representative. A common scalar content in particular global polynomial coordinates for a composed map need not be a unit.

## 1. Coefficient primes and the first norm point

Let \(n=N\prod_i p_i\), with \(N\) supported on the coefficient primes at most \(10^5\). At every \(p_i>10^5\) take the slope classes from [CoefficientPrimeBlock.md, §1](CoefficientPrimeBlock.md), namely
\[
 [-GH]_{p_i}=[KH]_{p_i}=0,\qquad [UH]_{p_i}=1,\qquad [VH]_{p_i}=t_i .
\]
The last bits are selected by the invertible-diagonal construction in that note, using only the known \(n\). The brackets denote nonsquare bits. On the original \(b=1\) chart, \(U=k(k+1),V=k-1,H,K,G\) are squarefree, have pairwise disjoint roots over the algebraic closure for these primes, and have total degree nine. The five monomials \(GH,KH,UH,VH,H\) in the five independent square classes are independent. Thus each prescription of the four preceding signs and any chosen sign for \(H\) is achieved away from the labels. Indeed the elementary character expansion and the Weil bound yield at least \(p/32-8\sqrt p-9>0\) parameters. The minus in \(-GH\) only changes a prescribed sign.

One may choose the sign of \(H\) at each \(p_i\) to match any preliminary reference in the [three-case progression](../conditional/SchinzelFibres.md). Then these are still permissible reference slopes satisfying its equation (3), with \((H/n_0)=(K/n_0)=(-G/n_0)\) unchanged. Equally, one may choose the new residues first and set the dyadic sign in that progression from their Jacobi product. Either construction preserves the two whole Hilbert products used to twist the first relative norms [in TwoNorms.md](../descent/TwoNorms.md). At split primes above a coefficient prime the new pair of individual Hilbert signs can be used for the actual new base pair; the sign requirement for reciprocity is on their product. At \(2,3,7\) and at the remaining small coefficient primes retain the original local prescriptions. At every other prescribed \(p>10^5\) choose the initial base away from all the labels, which also gives original local solubility. Add any necessary small fixed primes to this initial stage. The reference CRT on \(a\) with fixed \(b\) is unchanged since \(b\) is a unit at the large coefficient primes. The direction-surface local argument at a large coefficient prime of \(n\) needs precisely the nonzero units \(K,G\) and the distinct roots of the original forms, which these choices preserve.

Choose the first rational norm point \(P_0\) as in the universal construction. At the further finite model and twist primes introduced before choosing \(P_0\), outside the prescribed set and above \(10^5\), choose preimages with \(\Psi\) a unit. There the relevant twist constants are local norms; away from recorded integral-model primes every unit is a norm from the unramified relative extension. These choices use the same admissible local conditions as the original construction with all labels required nonvanishing.

## 2. Local endpoints through a primitive vanishing block

The following explicit finite-field argument applies to both rational lines. Work at an odd good-model prime \(p>10^4\) where four geometric block forms \(L_i\) are nonzero and pairwise nonproportional in the two base variables. Their coefficients and the four quadratic block algebras can be permuted by Frobenius. In the application the orbits have degrees at most two. All coefficients defining the relative quadratic characters are units. A primitive initial base \(B_0\) has, in multiplicative block coordinates, a point \((r_i,s_i)\) with \(r_i s_i=\alpha_i=L_i(B_0)\). Assume no block is \((0,0)\). Let \(J\) be a nonzero homogeneous polynomial of degree at most twenty on the endpoint base after reduction.

An actual line through the initial point with second block vector \((x_i,y_i)\) is obtained by taking two rational base vectors \(W,V\) and solving
\[
 x_i y_i=L_i(V),\qquad r_i y_i+s_i x_i=L_i(W).
 \tag{1}
\]
Indeed along the line of vectors \(rP_0+sP_1\) the block norms are the four \(L_i\) evaluated on \(r^2 B_0+rsW+s^2 V\). We will select \(V\) with \(J(V)\det(V,B_0)\ne0\).

For \(\alpha_i\ne0\), divide the block by its base element and write it as \(u_i+v_i\sqrt{e_i}\) in the corresponding quadratic algebra over the residue field of \(L_i\). Equation (1) reduces to one square-root condition on
\[
 D_i(V)/e_i,\qquad D_i(V)=L_i(W)^2-4\alpha_i L_i(V).
\]
The omitted factor \(4\alpha_i^2\) is square. Demand \(D_i(V)\ne0\), so the resulting solution is étale over the base variables. When \(\alpha_i=0\), primitivity forces a nonzero factor in a split block over its residue field. With \((r_i,s_i)=(r_i,0)\) and \(L_i(W)\ne0\), use
\[
 y_i=L_i(W)/r_i,\qquad x_i=r_i L_i(V)/L_i(W).
\]
The two equations have nonsingular Jacobian in these two unknowns. This deals with all valuations of the original vanishing norm, even if the integral direction model has bad reduction at this particular initial point.

For explicit uniformity choose \(W\) avoiding the four original lines. Choose \(V_1\) avoiding the kernels of the four \(L_i\), the zeros of \(J\) and the direction \(B_0\). The at most four affine lines \(D_i(V)=0\) are pairwise nonparallel. Among the \(p\) affine lines parallel to \(V_1\), choose \(V=V_*+\tau V_1\) avoiding their at most six geometric intersection points. The \(D_i(V)\) for nonzero initial blocks now have distinct geometric \(\tau\)-roots, including all conjugates. A square sign over any finite residue extension is equivalent to the same quadratic sign of its norm down to \(\mathbf F_p\). The orbit norm polynomials are therefore nonzero, pairwise coprime and squarefree with total degree at most four. There are at most four independent sign tests. Their character expansion gives a lower bound \(p/16-3\sqrt p\) before deleting zeros. Removing the at most four discriminant roots and at most twenty-one zeros of \(J(V)\det(V,B_0)\) still leaves a positive count. The lifting Jacobians are invertible blockwise also under restriction of scalars. Taking arbitrary integral lifts of \(V,W\), Hensel's lemma therefore solves the *actual* equations with the actual initial block coordinates over \(\mathbf Q_p\). In particular a nonempty open set of local directions admits a line endpoint with the requested primitive unit base. The nonzero determinant ensures it is a genuine second point.

## 3. Preserving all large fixed-prime endpoints on both lines

On the first norm variety the four labels are the two conjugates of \(L_K,L_G\). Before choosing its line, put **every** previously unrestricted \(p>10^5,\ p\nmid n\), with \(p\mid\Psi(B_0)\) into the list for changing endpoint. All genuinely old prescribed large external primes already have \(\Psi\) a unit. All further bad integral-model primes needed before choosing the norm point were treated in §1. At an unrestricted prime, the base and all four geometric blocks are primitive by integral strong approximation on the deleted-open model. If a \(K\) or \(G\) block vanishes, the relative norm must split at the selected degree-one residue place; equivalently this is the \(nV\) or \(nU\) sign from the first norm. In every case §2 with \(J=\Psi\) produces the unit endpoint. The first direction surface has trivial Brauer group modulo constants by the calculation of [UniversalFour.md, §2](../descent/UniversalFour.md), so all these changes are compatible with its weak approximation. Keep the original choices at \(n\), infinity, the dyadic and other small places and the extra prime used to enforce irreducibility. That extra prime is chosen from the outset outside \(\Psi(B_0)\).

After choosing the first line, take all new discriminant, determinant, content, denominator and resultant primes into the fixed set for the next stage. This includes every prime where the first map \(\phi\) has bad reduction, or where the four homogeneous roots of \(P(\phi),N(\phi)\) meet or fail to be separable. At such a large external prime already in the endpoint list use its chosen unit endpoint. At any other such prime the retained endpoint \(P_0\) itself has its original primitive \(\Psi\) a unit. Independent choices of a representative for a direction do not remove these points on its projective parameter line. As in the earlier construction the finitely many affine lifts can also be matched by shifting and scaling the complementary vector. The reference parameter for the Gaussian twists can therefore be chosen in these unit opens, retaining the original signs at two and infinity. Enlarging the list in this fashion is compatible with the two Gaussian Jacobi products by the same reference argument of [UniversalFour.md, §5](../descent/UniversalFour.md). At further new twist primes outside these old data, the first map has good reduction and a point of its parameter line avoiding \(\Psi(\phi)\) exists by its degree at most twenty. The two Gaussian norm twists are local norms there. Inert places see unit root elements, and the split places allow all units. Leading coefficients of the root models which can interfere with this statement have already been placed in the old fixed set.

Now take the second norm point \(Q_0\). Handle every previously unrestricted large external prime where \(\Psi\) on its original primitive slope vanishes **before** selecting the second line. At a place where \(P(\phi),N(\phi)\) are units, the Gaussian direction surface has good reduction, hence its algebraic Brauer evaluations are constant, as used in [FourPlaces.md, §4](../descent/FourPlaces.md). Here §2 applies with \(J=\Psi\circ\phi\), of degree twenty and nonzero at good-model primes. If \(P(\phi)\) or \(N(\phi)\) vanishes, its degree-one Gaussian block is primitive at \(Q_0\). Thus \(p\equiv1\bmod4\), since an inert Gaussian norm with zero reduction would force both entries of the block to vanish. All four Gaussian blocks split over their respective \(\mathbf Q_p\)-algebras. Section 2 again gives a suitable endpoint. To justify changing its Brauer evaluations, observe that the direction surface itself has a \(\mathbf Q_p\)-line. In the characteristic-zero trace equations \(L(ez^2)=0,\ L(vez^2)=\lambda^2\), here \(e=-1\). Choose \(i\in\mathbf Q_p\) with \(i^2=-1\); the line is
\[
                         z=(s+tv)/i,\qquad\lambda=t .
\]
Coefficient extraction for \(L\) verifies both equations. A smooth intersection of two quadrics in \(\mathbf P^4\) containing a rational line is rational over its ground field. For example, projection from that line is birational to the plane of projective two-planes containing it, since in a general such plane the two conics share the fixed line and their residual lines meet in one point. Its Brauer group over \(\mathbf Q_p\) is consequently constant. This argument also applies when this *direction model* lacks good reduction at \(Q_0\). Thus all these replacements preserve Brauer–Manin orthogonality, and the weak approximation theorem in the previous construction supplies one second line with all the prescribed local properties. Its generic nondegeneracy and its real irreducibility requirement are unchanged.

Finally all later new coefficient, discriminant, ramification, determinant and resultant primes of this line or of the octic are treated by the two alternatives just established. A large external prime in the second endpoint list has its alternate unit endpoint. Outside the list the original retained endpoint \(Q_0\) already has a unit slope there. Large external places prescribed before \(Q_0\) retain their chosen unit neighborhoods. Small primes and coefficient primes retain their specified local neighborhoods. Choose one primitive congruence class of final line parameters by CRT. Thus **every** large external prime in any of the fixed sets is excluded from the bad support of the final *primitive original slope*. This does not demand that every original coordinate polynomial be primitive in a global model at those places.

## 4. A small-prime sieve compatible with four failures

For final primitive binary parameters in a real box of size \(Y\), put \(X=Y^2\). Keep the marked directions of the nonvanishing irreducible octic from the four-place argument. Their mean \(k\) is at most \(3/4\). Its logarithmic cost is \(4\), and the complete composed label product has degree forty and size \(O_{n,S}(X^{20})\). Outside the finite fixed set sieve out **all** reduction roots of this latter product and the origin up to \(z_s=X^\eta\), using
\[
 \eta=2\cdot 10^{-6},\qquad D=X^\theta,\qquad \theta=124/125,\qquad
 v=4,\quad w=1/100,\quad u=400/399 .
\]
Use the primary marked sieve only above \(z_s\), with \(z=D^{1/4}\) and \(y=D^{1/u}\).

Here are the error margins for inserting this small sieve, in the method of [JointSixBound.md, §§2–3](JointSixBound.md). Its complete local density is at most \(41/p\) by degree, and that of the primary sieve is at most \(9/p\). Choose a sufficiently large absolute \(Q_0\) so the small density is below \(1/2\) and its harmonic mass in \((t,t^2]\) is at most \(50\) for all \(t\ge Q_0\). Include all primes through this absolute cutoff in the initially prescribed set. Those greater than \(10^5\) can already be made units, so the final numerical Selmer bound does not depend on a numerical Mertens threshold. On successive bands with endpoints \(z_s^{2^{-j-1}},z_s^{2^{-j}}\), use Bonferroni through even order \(900+2j\) and one further order for the lower weight. The telescoping lower weight and product upper weight have total additional modulus
\[
                    X^{\eta\sum_{j\ge0}(901+2j)2^{-j}}
                       =X^{0.003612}.
\]
Their relative complete-density error is below \(e^{-1500}\): the survival factor in one band exceeds \(e^{-100}\) and its normalized one-step discrepancy is bounded by \(e^{100}(50e/(901+2j))^{901+2j}\). Summing these bounds, then taking the products, gives the claimed error.

As in the linked proof, the primary Euler mass over \(z_s\le p<X\) is eventually below \(9(\log(1/\eta)+1)<128\). Including the sieve weights and dividing by primary survival costs at most \(e^{6\cdot128}\), and the singled-out prime sum is bounded. Thus \(e^{-1500}\) costs less than \(10^{-6}\) in the normalized final bound. The octic has no rational projective zero. Its shortest-vector lattice discrepancy after summing thickened cosets is at most
\[
   O\!\left(X^{0.003612}(D+Y\sqrt D)(\log X)^C\right)
          =O\!\left(X^{0.999612}(\log X)^C\right).
\]
The minimum of the intersected lattice is at least the primary minimum; the nonzero octic is the only polynomial needed in that primary estimate. Removing primes below \(z_s\) in the small-\(s\) Selberg sum is handled by positivity of its multiplicative terms, exactly as in the linked note. The nonprimitive tail beyond \(z\) is \(O(Y^2/z+Y)\), negligible here. The sieve counts each distinct marked prime at most once, with the logarithmic term paying multiplicities; no squarefree sieve at large primes is used.

The linear-sieve functions and integral are those of [FourPlaces.md, §5](../descent/FourPlaces.md). Before reducing the level, use \(4^{15}<3^{19}\) to bound the dimension-one Richert expression by
\[
 \frac{400}{399}\left(4+\frac34\frac{\log4}{\log3}\right)
 <\frac{1980}{399}.
\]
Replacing \(X\) by \(D\) in the two sieve endpoints changes only the logarithmic cost by \(4u(1/\theta-1)\). The sum is below \(4.995\), leaving a fixed margin for all the preceding errors. Hence a positive multiple of \(X(\log X)^{-C'}\) primitive parameter pairs survives with at most four distinct marked primes. If \(k=0\), the fixed finite Galois description has no marked directions outside finitely many primes, and the small sieve alone suffices. All other unfixed primes pass the original local conditions from the two norm lines. The composed base map has finite degree, so infinitely many slopes result.

## 5. Counting remaining Selmer coordinates

For all sufficiently large \(X\) with the fixed \(n\) and fixed construction, at most \(10\,000\,001\) distinct unrestricted primes divide the full composed label product. Indeed each is greater than \(X^\eta\) and its absolute value is \(O_{n,S}(X^{20})\). The support of every global Kummer coordinate is contained among the primes of \(2n\Psi\) and the real sign. Large external primes in the fixed sets contribute no support by §3. All \(p_i\mid n\) above \(10^5\) have both valuation bits uniquely determined by the remaining square classes via the invertible block of §1 of [CoefficientPrimeBlock.md](CoefficientPrimeBlock.md). We allow two bits at each of the at most \(10^5\) remaining small primes, two at each large unrestricted support prime and two signs. This gives at most \(20\,200\,004\), within the stated bound. No independence among these remaining bits is needed.

The conclusion combines two earlier kinds of control for every fixed \(n\). It leaves both the possibility of some genuine \(H\)-place failures and of nonrational locally soluble covering classes.

[Exact finite checks and the rational sieve margin](verify_joint_four.py).
