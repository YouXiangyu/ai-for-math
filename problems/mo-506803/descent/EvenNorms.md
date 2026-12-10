# Why an ordinary norm test can miss local insolubility

Let $c>1$ and $n>1$ be distinct positive squarefree rational integers and write $d=cn$. Assume the conic $C:s^2+3v^2=4cw^2$ has a rational point. Over $v\ne0$ put
$$
 t=c(w/v)^2,\quad (s/v)^2=4t-3,\quad H=2t^2-1,\quad K=6t^2-8t+3,\quad G=2t^2+1 .
$$
These are the affine forms in the Nakao pencil with $(a,b)=(t,1-t)$, so $U=t$ and $K=U-3V,\ G=3U-V$. Consider the remaining quadratic character of $\mathbf Q(\sqrt d)$ in this pencil.

**Proposition.** There is a positive-density set of rational primes $p$ such that one can choose a local point of $C$ with $v_p(G)=2$ and $v_p(H)=v_p(K)=0$ for which the original genus-one covering has no $\mathbf Q_p$-point. At each such prime all three of $G,H,K$ are local norms from $\mathbf Q_p(\sqrt d)$. Given any finite set of locally compatible open conditions on $C$, and any positive integer $M$, infinitely many rational points of $C$ meet those conditions and exhibit this failure at $M$ additional distinct primes. This concerns the full rational conic. A chosen cyclic subgroup of integral Pell points has different approximation properties.

## The residue field above a root of G

Take $\delta^2=-2$, $F=\mathbf Q(\delta)$, and $t_0=\delta/2$. The residue field of a point above $G=0$ is
$$
 L=F\big(\sqrt{c\,t_0},\sqrt{4t_0-3}\big).
$$
The norms to $\mathbf Q$ of the two radicands have square classes $2$ and $17$, respectively. The norm of their product has square class $34$. Thus none of the three radicands is a square in $F$, and $L/F$ is biquadratic. Its three quadratic intermediate extensions come from exactly these radicands. If $L$ contained a rational quadratic field other than $F$, one of the radicands would be a rational number times a square in $F$. Its norm would then be a rational square. Hence $F$ is the unique quadratic subfield of $L$. In particular the degree-eight fibre over the quadratic divisor $G=0$ is irreducible over $\mathbf Q$.

Let $E=\mathbf Q(\sqrt c,\sqrt d)$. Since $c,n>1$ are distinct and squarefree, $c,d$ are independent rational square classes. The totally real biquadratic field $E$ has trivial intersection with $L$. An automorphism of $LE$ fixes $L$ and changes both square roots in $E$ to their negatives. Extend it to the Galois closure over $\mathbf Q$. By Chebotarev the corresponding conjugacy class supplies a positive-density set of primes. Away from the finitely many exceptional primes, they have a degree-one place in $L$, and $(c/p)=(d/p)=-1$. In particular $-2$ is a square in $\mathbf F_p$.

At a degree-one place, the reductions of $ct_0$ and $4t_0-3$ are nonzero squares. We exclude $2,3,17$ and primes dividing $cn$. Since $G$ has a simple root there, choose $t$ close to that root with $v_p(G(t))=2$. The two nonzero square tests survive, hence $t$ lifts to $C(\mathbf Q_p)$ with $v=1$. Both $H$ and $K$ remain units, since at $G=0$ they equal $-2$ and $-8t$. The unramified quadratic extension $\mathbf Q_p(\sqrt d)$ has norm group exactly the nonzero elements of even valuation. This proves the three local norm claims, including the one at $G$.

## Failure in the actual two quadrics

At a root modulo $p$ of $G$ one has $a=t,\ H=4a^2,\ V=3U,\ K=-8U$. The two covering quadrics
$$
 H u^2=-Gz^2+4nUD^2,\qquad H v_f^2=Kz^2-4nVD^2
$$
give, modulo $p$, first $a^2u^2=nU D^2$. The class of $nU=nt$ is $d$, so $u=D=0$ modulo $p$. The other equation then gives $a^2v_f^2=-2U z^2$. Here $U=t$ has the square class $c$, and $-2$ is square modulo $p$. Therefore $v_f=z=0$ modulo $p$ as well. No primitive local point exists. These local conditions are open. Weak approximation on the rational conic combines any chosen $M$ of them with prescribed compatible conditions at disjoint places. Varying the point inside a real open interval gives infinitely many distinct rational points.

## A small example

For $n=1019$ and $c=58657$, take $p=67$. On the affine slope line the integer $t=-1015$ gives
$$
 G(t)=2060451=67^2\cdot459,\qquad t\equiv57\pmod {67}.
$$
Modulo $67$ one has $4t-3\equiv15^2$ and $t\equiv c\cdot30^2$, so this local slope lifts to the base conic over $\mathbf Q_{67}$. The two Legendre symbols $(c/67)$ and $(cn/67)$ are both $-1$, whereas $(-2/67)=1$. This local calculation rules out the particular fibre. It has no implication of insolubility for the surface $X_{1019}$.

The [Lean certificate](EvenNorms.lean) checks the obstruction over a field and its specialization at 67.

The Antigravity consultation with Gemini 4 Carbon High suggested examining the degree-eight residue field for the earlier constant $2017$. The norm computation above works for general $c$. The claimed local implication is checked directly against both defining quadrics.
