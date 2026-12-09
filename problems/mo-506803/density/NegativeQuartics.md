# Local choices and three positive Jacobi signs on the negative quadratic base change

Let $n>0$ be squarefree and coprime to $290$. Fix any finite set of primes. Enlarge it to a set $S$ containing $2,3,7$ and all primes of $n$. Write $n=3^\delta n_0$. Put
$$
 \begin{aligned}
 a&=-(x^2+5y^2),& b&=4y^2,&
 P&=-(x^2+y^2),& M&=-(x^2+9y^2),\\
 U&=aP,& V&=bM,& w&=x^2+9y^2,\\
 H&=M^2-2b^2=x^4+18x^2y^2+49y^4,\\
 K&=M^2+2b^2=x^4+18x^2y^2+113y^4,\\
 G&=P^2+2a^2=3x^4+22x^2y^2+51y^4 .
 \end{aligned}
$$
Take primitive positive integer pairs $(x,y)$ satisfying the congruences below. Then $a,b$ are coprime since $x$ is odd and $(x,y)=1$. The Jacobian has coefficients $A=nUK>0$, $B=nVG<0$ and $A-B=nH^2$. The root image at zero times the covering class $(-UV,nUH)$ is $\alpha=(-GK,HK)$ in the first two Kummer coordinates. Thus the two classes have identical local solubility tests.

**Claim.** One primitive residue class of pairs modulo a fixed integer suffices to make the covering soluble at infinity, all of $S$ and all primes outside $S$ not dividing $HKG$. The three positive integers $H,K_0=K/9,G$ are pairwise coprime and prime to $S$. Their Jacobi signs satisfy
$$
 (-nU/H)=(nV/K_0)=(nU/G)=+1. \tag{1}
$$
All three conclusions hold for every primitive pair in the class. In particular each group has an even number of prime divisors of odd multiplicity at which its required sign is negative.

## 1. Odd congruences

Prescribe $x\equiv13,\ y\equiv1\bmod27$. Then $H,K,G\equiv8,18,1\bmod27$, respectively. In particular $K_0\equiv2\bmod3$, and both entries of $\alpha$ are squares in $\mathbf Q_3$ after removing a factor $9$. This works also for $3\mid n$.

At every $p\in S$, $p\ge5$, other than the primes of $n_0$ greater than $7$, prescribe $x\equiv1,y\equiv0\bmod p$. Then $a=-1,b=0$, and $(H,K,G)=(1,1,3)$ modulo $p$. For $p=7$ the two entries of $\alpha$ are square units because $-3$ is a square. This includes $7\mid n$. For the other such primes $p\nmid n$, the first and second entries of $\alpha$ are units, and the second is square. As $p\mid B$ with $A$ a unit, the $B$-side rule in [Projection.md](Projection.md) gives local solubility for either parity of $v_p(B)$.

For each $p\mid n_0$, $p\ge11$, prescribe $y=1$ and $x=r_p$ modulo $p$, with
$$
 aPMHKG\ne0,\qquad \chi_p(-GH)=\chi_p(KH)=1. \tag{2}
$$
Here the expressions are evaluated at $(r_p,1)$ and $\chi_p$ is the quadratic character. Both coordinates of $\alpha$ are square units, since $-GK$ differs from $(-GH)(KH)$ by a square. All odd conditions can therefore be fixed before the dyadic choice.

For completeness, for $p\ge577$ each of the three degree-eight products $-GH,KH,-GK$ is squarefree in $x$ on $y=1$. For an even quartic $A_4x^4+B_2x^2+C_0$ check $A_4 C_0(B_2^2-4A_4 C_0)\ne0$; the only possible exceptional primes here are $2,3,7,17,113$. The three quartics have no common root in pairs outside $2,3$, by $K-H=4b^2$, $G+H=4a^2$ and $K=U-3V,G=3U-V$. Off the excluded roots, four times the indicator in (2) is
$$
 1+\chi_p(-GH)+\chi_p(KH)+\chi_p(-GK).
$$
At most $18$ residues are excluded, coming from three quadratics and three quartics. The Weil bound leaves a sum at least $p-21\sqrt p-72>0$. The following pairs $(p,r_p)$ cover the remaining primes at least $11$ other than $29$, through $p<577$. They can be checked by substitution and Euler's criterion.

~~~text
(11,0)  (13,0)  (17,8)  (19,4)  (23,2)  (31,2)  (37,9)  (41,0)
(43,2)  (47,5)  (53,7)  (59,3)  (61,23)  (67,8)  (71,1)  (73,2)
(79,1)  (83,1)  (89,10)  (97,2)  (101,1)  (103,2)  (107,4)  (109,1)
(113,1)  (127,0)  (131,0)  (137,9)  (139,5)  (149,1)  (151,3)  (157,0)
(163,5)  (167,4)  (173,0)  (179,5)  (181,12)  (191,7)  (193,1)  (197,2)
(199,11)  (211,1)  (223,3)  (227,0)  (229,1)  (233,0)  (239,1)  (241,1)
(251,4)  (257,3)  (263,1)  (269,1)  (271,2)  (277,31)  (281,8)  (283,2)
(293,6)  (307,0)  (311,0)  (313,3)  (317,0)  (331,0)  (337,1)  (347,0)
(349,11)  (353,13)  (359,1)  (367,3)  (373,3)  (379,4)  (383,2)  (389,11)
(397,7)  (401,0)  (409,14)  (419,6)  (421,0)  (431,3)  (433,7)  (439,1)
(443,2)  (449,1)  (457,4)  (461,1)  (463,0)  (467,5)  (479,3)  (487,3)
(491,1)  (499,8)  (503,0)  (509,3)  (521,0)  (523,3)  (541,4)  (547,1)
(557,1)  (563,5)  (569,2)  (571,3)
~~~

## 2. The dyadic choice and primitivity

The value $\epsilon=(H/n_0)$ is now fixed, including the empty value $+1$. Take $x\equiv1\bmod4$, and impose
$$
 y\equiv
 \begin{cases}
 0\bmod4 & \text{if }(-1)^\delta\epsilon=+1,\\
 2\bmod4 & \text{if }(-1)^\delta\epsilon=-1 .
 \end{cases}
$$
Then $w\equiv1\bmod12$ and $(2/w)=(-1)^\delta\epsilon$. In either case $H\equiv K_0\equiv1\bmod8$ and $G\equiv3\bmod8$. At $2$ the classes of $\alpha$ are $(5,1)$, realized by $X=5/4$ because $A$ is odd, $B$ is even and $5+4B\equiv5\bmod8$. At infinity the original covering coordinates are both positive, so its real square-class pair is the identity.

All prescribed pairs are primitive modulo the corresponding primes. The CRT supplies a common residue class of pairs. For example fix any positive $y$ in its class and then avoid each extra prime of $y$ in choosing $x$ by CRT. This gives infinitely many primitive positive pairs. The proof of (1) will use only the class and primitivity, so it applies in two-dimensional regions as well.

## 3. The three external product signs

The displayed congruences exclude all primes of $S$ from $H,K_0,G$. Pairwise coprimality follows from the identities in Section 1 and primitivity: at an odd prime dividing $H$ both $a,b$ are units and $K=4b^2,G=4a^2$, while a common zero of $K,G$ outside $2,3$ would force $U=V=0$, which is impossible. Moreover $w$ is prime to $6y$ and to $H,K_0,G$. Indeed modulo $w$,
$$
 H=-32y^4,\qquad K=32y^4,\qquad G=96y^4. \tag{3}
$$

At the primes of $n_0$, including $7$ if present, the three signs of $H,K_0,-G$ agree by (2) and the chosen residues at $7$. Therefore
$$
 (n/H)=(n/K_0)=(n/G)=(-1)^\delta\epsilon. \tag{4}
$$
For the first two identities use $H,K_0\equiv1\bmod4$ and $H,K_0\equiv2\bmod3$. For the third use $G\equiv3\bmod4$, $G\equiv1\bmod3$, so $(3/G)=-1$ and $(n_0/G)=(-G/n_0)$.

Modulo the odd prime factors of $H$ one has $U/V=(a/b)^2$, and modulo those of $G$ one has $V=3U$. Since $V=-4y^2w$ and $w\equiv1\bmod12$, reciprocity and (3) give
$$
\begin{aligned}
 (-U/H)&=(-V/H)=(w/H)=(H/w)=(-2/w)=(2/w),\\
 (V/K_0)&=(-w/K_0)=(K_0/w)=(2/w),\\
 (U/G)&=(3/G)(V/G)=(w/G)=(G/w)=(6/w)=(2/w).
\end{aligned}
$$
In the last line both $(-1/G)$ and $(3/G)$ are negative. Combining with (4) gives (1).

## 4. Individual places and the exact parity conclusion

At odd primes outside $S$, the linear factors $a,b$ never obstruct the covering. The prime factors of $P,M$ are $1\bmod4$, since $-P=x^2+y^2$ and $-M=x^2+9y^2$ with primitive pairs away from $3$. Also
$$
 H=(x^2+7y^2)^2+(2xy)^2.
$$
An odd prime dividing both terms inside this norm would have to be $7$ by primitivity, and the chosen residue excludes $7$. Thus every prime of $H$ is $1\bmod4$.

By the exact collision rules of [Projection.md](Projection.md), at any odd-multiplicity prime of $H,K_0,G$ the covering is locally soluble exactly when the corresponding individual sign in (1) is positive. As each Jacobi product in (1) is positive, each of the three counts of negative signs at odd multiplicity is even. For the full count of failures, a caveat matters. At an even-multiplicity prime of $H$ there is no failure, since $-1$ is square there. At an even-multiplicity prime of $K_0$ the sign test is still required when $-n$ is square, and at an even-multiplicity prime of $G$ it is still required when $n$ is square. Thus (1) alone only proves parity for the odd-multiplicity failures. It proves parity of **all** failures in each group if $K_0,G$ are squarefree, or if the residual even-multiplicity failures have separately been ruled out.

## 5. Root fields for the marked sieve

These statements concern the three quartics on $y=1$. At a root of $H$, $(a-b)/b=\eta$ with $\eta^2=2$ and $x^2=-9-4\eta=-(1+2\eta)^2$. Hence the field is $\mathbf Q(\sqrt2,i)$ of degree four. The class $-nU$ there is that of $-n\eta$. This is not a square in the field: otherwise one of $n\eta,-n\eta$ is square in $\mathbf Q(\sqrt2)$, contradicting its negative norm.

At $K$ take $\xi=(a-b)/b$, with $\xi^2=-2$, and at $G$ take $\xi=(a+b)/a$ with the same square. The respective values of $x^2$ are $-9-4\xi$ and $(-11+4\xi)/3$. Their norms from $\mathbf Q(\sqrt{-2})$ are $113,17$, so both give degree-four fields. The classes of $nV,nU$ at these two roots are each that of $n\xi$, whose norm is $2n^2$. It is nonsquare even after the indicated quadratic extension in either case, since neither $2n^2$ nor its quotient by $113$ or $17$ is a rational square. These field calculations also prove the three irreducibilities.

For each quartic, away from finitely many primes the roots correspond to degree-one prime ideals of its root field. The required sign is the splitting character of the nontrivial quadratic extension adjoining the indicated square root. Thus the prime-ideal form of Chebotarev, with ideals of degree at least two negligible, gives mean marked-root count $1/2$ for each group. This is an individual mean, requiring no independence between the three fields.
