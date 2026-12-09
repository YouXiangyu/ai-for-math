# Algebraic control of the quadratic factors

Use $U=a(a+b), V=b(a-b), H=(a-b)^2-2b^2, K=(a-b)^2+2b^2, G=(a+b)^2+2a^2$. Then $K=U-3V$, $G=3U-V$, $H^2=UK-VG$. At odd primes outside $n$ dividing $K,G,H$ we seek respectively the nonzero square classes $nV,nU,nV$. At $H$ one also needs $-1$ to split. There $U/V$ is already a square.

## Exact conic condition

The first equation $Vv^2+Uw^2=Hy^2$ is independent of $n$. Put $s=a+b,\ t=a-b$, so $h=t^2+2st-s^2=2H$. Write $j=t(t-s),\ k=s(t+s)$ and $Q=jv^2-kw^2+hy^2$. Its zero set is that of the first equation. Define
$$
A=(t-s)(v-y),\quad B=(t+s)(w-y),\quad Z=A-B,
$$
$$
X=(t+s)(jv-kw+hy),\qquad Y=t(t+3s)A+s(s-t)B .
$$
Then
$$
2(t-s)(t+s)^3Q=X^2+Y^2-2sthZ^2.
$$
The explicit inverse up to a scalar, and both directions of the integral equivalence after removing a square denominator, are proved in [Descent.lean](Descent.lean). In the range $a^2>b^2,\ H>0,\ ab\ne0$ the conic has a nontrivial rational point exactly when $2(a+b)(a-b)H$ is a sum of two integer squares. For a primitive pair the three factors have no common odd prime in any pair. This is precisely the even-valuation test on primes congruent to 3 modulo 4 in each factor. This test does not address the other conic.

For example $n=1019,\ a=7,\ b=2$ gives $a+b=9,\ a-b=5,\ H=17,\ K=33,\ G=179,\ U=63,\ V=10$. Both $-GH$ and $KH$ are nonzero squares modulo 1019. But at 3, which divides $K$ to odd order, $nV=2\bmod3$ is a nonsquare. From $Hw^2+4nVD^2=Ky^2$, the valuation on the left is even unless $w=D=0$, whereas the right has odd valuation when $y\ne0$. There is no common projective point over $\mathbb Q_3$ on this particular fibre.

## A quartic identity without zero residual square roots

The binary quartic
$$
J=a^4+12a^3b-10a^2b^2-4ab^3-3b^4
$$
has two presentations
$$
J=KH+16a^2V=16a^2U-G(5a^2-2ab+3b^2).
$$
If $a,b$ are coprime, $3\nmid a$, and $J(a,b)=nd^2$ with integer $d$, every odd $q\mid KGH$ satisfies $q\nmid nd$. Indeed $a$ cannot vanish modulo $q$ because then $KHG=-3b^6$. At $K$ or $H$, $V$ cannot vanish, and at $G$, $U$ cannot vanish. This argument and the nonzero square roots $4aV/d$ and $4aU/d$ are proved for arbitrary fields of characteristic different from 2 in [Quartic.lean](Quartic.lean).

These identities explain a positive construction and its scope. The equation $J(a,b)=nd^2$ is itself a quartic twist, and we have not proved that every admissible $n$ arises. Moreover, for a slope in the exact conic range with $a,b$ primitive, the squarefree odd part represented this way must be $1$ or $3\bmod 8$. Indeed $a$ cannot be even and $b$ odd since then $H\equiv3\bmod4$ is positive. For $a$ odd and $b$ even, $J\equiv1\bmod8$. For $a,b$ odd, $h_0=H/2$ is odd and $1\bmod4$, so $J/4=h_0(h_0+2b^2)+4a^2V\equiv3\bmod8$.

## Compatibility calculation and limitations

Use $\delta^2=-2,\epsilon^2=2$. At $K$ specialize $(a,b)=(1+\delta,1)$, at $G$ specialize $(1,\delta-1)$, and at $H$ specialize $(1+\epsilon,1)$. Denote the six real and radical coefficients of $J/V,J/U,J/V$ in that order by $R_K,S_K,R_G,S_G,R_H,S_H$.

For a general homogeneous quartic, taking these six coefficients is an injective rational linear map from dimension five. Vanishing in all three fields requires divisibility by $KGH$, which has degree six. The sole linear relation is
$$
S_K-S_G-6R_H+8S_H=0,
$$
as can be checked on the five monomials. Thus the three ratios are prescribed squares $(x+y\delta)^2,(z+w\delta)^2,(u+v\epsilon)^2$ exactly when
$$
xy-zw=3u^2-8uv+6v^2=(u-2v)^2+2(u-v)^2 .
$$
Nonzero values in the number fields do not by themselves guarantee nonzero reductions at every prime. The specific polynomial above avoids that issue when $3\nmid a$.

No nonzero homogeneous quadratic $J=Aa^2+Bab+Cb^2$ can achieve all three square identities. [Obstruction.lean](Obstruction.lean) proves this assertion for the six rational coordinate equations. Explicitly, putting $k=2A+B,\ g=B-2C,\ r=(A-B-C)/2$, the values are $k+r\delta,\ g-r\delta,\ k+(3k-g)\epsilon/4$. If the first two are squares, $xy=-zw$ and $k=x^2-2y^2,\ g=z^2-2w^2$. If the third is also a square, taking its field norm gives
$$
2m^2=4kg-(k-g)^2,\qquad m=2(u^2-2v^2).
$$
The checked proof clears denominators, shows $x,y,z,w$ are all even by congruences modulo 32, and descends on the sum of absolute values.

There is also a real obstruction in every degree to forcing all residue conditions by one uniform identity. If $J/V$ is a nonzero square at $H=0$, then $J(1+\sqrt2,1)$ and $J(1-\sqrt2,1)$ have opposite signs. Consequently $J(T,1)$ has a real root between them, where $KH<0$. In particular $KH$ cannot be a square in the entire algebra $\mathbb Q[T]/J(T,1)$. This rules out a simultaneous polynomial-square identity, but it does not rule out particular specializations or other methods.

## A second residue pair and the prime 3

There is a two-parameter variant with $u,v$ odd:
$$
J_{u,v}=\frac{3u^2-v^2}{2} KH +16u^2 a^2 V.
$$
The first example uses $u=v=1$. Modulo $G$ one has $V=3U$, $K=-8U$, $H=4a^2$, giving $J_{u,v}=16v^2a^2U$ there. At $K$ and $H$ the other coefficient is $(4ua)^2$. Taking $(u,v)=(5,1)$ gives $J_{5,1}=37KH+400a^2V$. The only extra potentially exceptional prime is 5, where neither $2$ nor $-2$ is a square, so no primitive pair has $5\mid KGH$. Thus the same nonvanishing argument works. Under the same first-conic assumptions as above the odd squarefree part, if positive, must now be $5$ or $7$ modulo 8, since $37\equiv5\bmod8$. These are necessary residue bounds, not statements of coverage.

For either example imposing nonvanishing at *every* odd prime precludes $3\mid n$. Indeed modulo 3 one has $K=a(a+b)$ and $G=b(b-a)$. Their product vanishes at every point of the projective line over $\mathbb F_3$. Consequently a general construction would have to allow a separate treatment at 3.

## Obstruction to a quadratic change of base

A natural attempt to use a rank-four fibration result is a quadratic cover $Y^2=F(a,b)$ with homogeneous quadratic $F$. To split both imaginary quadratic points $K,G$ by the required extensions, put $J=F/n$ and require $J/V$ at $K$ and $J/U$ at $G$ to be nonzero squares. To absorb the $-1$ condition at the two rational linear factors and at $H$, ask that $F(1,1),F(-1,1)$ and $F(1+\epsilon,1)$ be negative squares in the respective fields (meaning minus a nonzero square). These demands cannot hold together.

Use $k,g,r,x,y,z,w$ from the quadratic calculation above. Let $d$ be the smaller of the 2-adic valuations of $k,g$. Both are nonzero since $x^2=2y^2$ has no nonzero rational solution. The identity $r=2xy=-2zw$ gives $v_2(r)\ge d$, since $v_2(x^2)$ and $v_2(2y^2)$ have opposite parity whenever both terms are nonzero.

If the valuations differ, then $4J(1,1)=3k-g-4r$ and $4J(-1,1)=k-3g+4r$ after division by $2^d$ are odd units differing by 2 mod 4. Their ratio is not a 2-adic square. If both valuations are $d$, then $k/2^d$ and $g/2^d$ are congruent modulo 4. For even $d$ this follows on rescaling $x,y,z,w$ by $2^{-d/2}$: $x,z$ are odd units and $y,w$ have matching parity by $xy=-zw$. For odd $d$ rescale by $2^{-(d-1)/2}$: $x,z$ are even and $y,w$ are odd units, giving equal valuations of $x,z$ unless both vanish. Thus $(x^2-2y^2)/2$ and $(z^2-2w^2)/2$ agree modulo 4. It follows that the norm of $J(1+\epsilon,1)$, divided by $2^{2d}$, equals
$$
\left(\frac{3k-g}{2^{d+1}}\right)^2 - 2\left(\frac{k}{2^d}\right)^2\equiv 7\bmod 8.
$$
This is incompatible with $F(1+\epsilon,1)$ being minus a square. This obstruction is specific to the stated splitting requirements.
