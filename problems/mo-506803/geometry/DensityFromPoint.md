# A positive-rank fibre gives Zariski density on $X_n$

Let $n>0$ be rational. On the smooth diagonal quartic $X_n:x^4+y^4+z^4=2n^2D^4$ write
$$
  u=x+y,\quad v=x-y,\quad W=nD^2,\quad T=x^2+y^2+z^2 .
$$
Consider the two rational pencils
$$
        k=\frac{T+2W}{z^2-v^2},\qquad
        l=\frac{T+2W}{z^2-u^2}.
$$
The second is obtained from the first by changing the sign of $y$. Each extends to a morphism on the whole surface, as follows from
$$
 (T+2W)(T-2W)=(z^2-v^2)(u^2-z^2).
$$
For example $k=[T+2W:z^2-v^2]=[u^2-z^2:T-2W]$ wherever either pair is nonzero. If both pairs vanished then $T=W=0$ and $u^2=v^2=z^2$, implying $T=2z^2$ and hence vanishing of all coordinates. The same proof works for $l$.

**Proposition.** If for a rational $k_0\notin\{0,1,-1\}$ the smooth fibre $F=\{k=k_0\}$ has a rational point and its Jacobian has positive rank, then $X_n(\mathbf Q)$ is Zariski dense.

**Proof.** The curve $F$ has infinitely many rational points. The two pencils satisfy
$$
          kl=-\frac{T+2W}{T-2W},\qquad
          l+\frac1{k_0}=-\frac{4n D^2}{k_0(T-2W)}\quad\text{on }F.
$$
These are equalities of rational functions. The plane $D=0$ meets $F$ geometrically (it is a positive-degree hyperplane section on the degree-four genus-one curve). At such a point $T$ cannot vanish: the two equivalent fibre equations $T+2W=k_0(z^2-v^2)$ and $k_0(T-2W)=u^2-z^2$ would force all coordinates to vanish. Thus $l+1/k_0$ has even vanishing order at least two there. The right-hand side is not identically zero since $F$ contains a rational point and no rational point of $X_n$ can have $D=0$. Consequently $l|_F$ is nonconstant and is ramified over $l=-1/k_0$.

The $l$-fibre above this value is smooth. Indeed, writing the generic equations in the notation of [the pencil proof](PositiveRank.md), the singular parameter values are contained in $\{0,1,-1,\infty\}$ and the roots of $H=l^2-2l-1,\ K=l^2-2l+3,\ G=3l^2+2l+1$. The last three polynomials have no rational roots. Since $k_0$ is finite, rational and different from $0,\pm1$, so is $-1/k_0$.

Take the smooth open base $U$ obtained by excluding those parameter values. On $U$ the relative $2$-covering $\Phi:X_{n,U}\to E_U$ of the smooth elliptic pencil is finite étale. One can see this directly using its diagonal equations. Over an étale cover of $U$ the nonvanishing three square-class representatives acquire square roots; the model is then the usual multiplication-by-two covering of $E_U$. Equivalently, apply the standard full $2$-descent model in [Colliot-Thélène and Skorobogatov, equations (9) and (11)](https://arxiv.org/pdf/2612.02859#page=10) where the shifts and their differences are invertible. For every positive integer $N$ the inverse image of $E_U[N]$ under $\Phi$ is therefore a finite étale scheme over $U$.

The rational torsion on any elliptic curve over $\mathbf Q$ is killed by one absolute integer $N$ by Mazur's torsion theorem; in this family full rational $2$-torsion permits $N=24$. Thus any rational point lying over $U$ whose fibrewise image is torsion belongs to that finite étale scheme. The curve $F$ cannot be a component of its closure, since every such component maps unramifiedly above $U$ and the restriction of $l$ to $F$ ramifies at a point above $-1/k_0\in U$. A smooth irreducible curve not contained in a closed finite union of curves meets it in only finitely many points. The finitely many excluded $l$-fibres likewise each meet $F$ in finitely many points.

It follows that infinitely many points of $F(\mathbf Q)$ lie on $l$-fibres where their Jacobian images have infinite order. Since $l|_F$ is nonconstant, infinitely many distinct rational $l$-values occur. Every corresponding smooth fibre contains infinitely many rational points. A proper closed subset of a surface has only finitely many irreducible curve components, so it cannot contain all these rational points. $\square$

**Corollary.** For any positive rational nonsquare $n$, $X_n(\mathbf Q)$ is either empty or Zariski dense. Indeed, starting from one point, [the negative-slope procedure](PositiveRank.md) produces the smooth positive-rank fibre required in the proposition. This gives no assertion of nonemptiness for a coefficient for which an initial point is unknown.


## The Hilbert property over the ground field

**Corollary.** Under the hypotheses of the preceding corollary, if $X_n(\mathbf Q)$ is nonempty then it is not a thin subset of $X_n(\mathbf Q)$ in the sense of Hilbert irreducibility. Equivalently $X_n$ has the Hilbert property over $\mathbf Q$.

Use all six genus-one fibrations over $\mathbf Q$ of the [pencil classification](Pencils.md). Their fibre classes are $F_{ij}=C_i+C_j$ for $i<j$, where $\sum_i C_i=2H$ and $H$ is the hyperplane class. Thus
$$
                         \sum_{i<j} F_{ij}=6H .
$$
A geometric irreducible curve contained in a fibre of every pencil would have intersection zero with every $F_{ij}$, impossible for a nonzero curve since $H$ is ample. The common vertical divisor locus is therefore empty, so its complement is the whole geometrically simply connected K3 surface. The ground-field Hilbert property follows from the density established above and [Demeio, *Elliptic fibrations and Hilbert property*, Theorem 1.2](https://arxiv.org/pdf/1808.09808#page=2). The generic fibres need not have rational sections for that theorem. $\square$

For example, on each fixed pencil the set of rational slopes with a rational point on the cover and a positive-rank Jacobian is nonthin when $X_n(\mathbf Q)$ is nonempty. Remove the proper closed locus of singular fibres and the closure of the finite étale inverse image of the bounded-order torsion, as in the proof of the proposition. The remaining rational points are still nonthin on $X_n$. If their slopes belonged to a thin set on $\mathbf P^1$, its inverse image would be thin as well: the geometric integrality of the generic fibre guarantees that pulling back each generically finite auxiliary cover of degree greater than one preserves its degree and integrality. This contradicts the Hilbert property.
