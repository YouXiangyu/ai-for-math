# Eliminating the linear-factor coordinates by varying one twisting prime

This note proves a deterministic Selmer statement for **each** slope meeting two matrix rank tests. The twisting prime need not have fixed signs at the linear factors. For a product of any fixed number of twisting primes, only the first prime needs adjustable signs. The final section gives the associated counting implication with the slope-extraction input made explicit.

## 1. Slope and row data

Fix $r\ge1$. Take $a>3b>0$ with
$$
 a\equiv5\bmod8,\quad b\equiv128\bmod256,\qquad a\equiv1,\ b\equiv3\bmod27.
$$
Write
$$
 P=a+b,\quad M=a-b,\quad U=aP,\quad V=bM,\quad
 H=M^2-2b^2,\quad K=M^2+2b^2,\quad G=P^2+2a^2,\quad g=G/9,\quad b'=b/(128\cdot3).
$$
Suppose $ab'PMHKg$ is squarefree and all prime factors of $PMH$ are $1\bmod4$. All seven factors are prime to $6$ and pairwise coprime. Indeed the congruences imply $v_3(G)=2$, $g\equiv2\bmod3$ and $v_3(b)=1$. Assume $H,K,g>1$.

Use $[s]_q$ for the nonsquare bit of a unit at an odd prime $q$. Suppose the following disjoint row sets are available.

* $\mathcal R_a$ consists of primes dividing $a$, all $1\bmod24$. The matrix $([s]_q)$ with $q\in\mathcal R_a$ and $s$ running over the prime factors of $H,g$ has kernel exactly the span of the two column-group indicators.
* $\mathcal R_b$ consists of primes dividing $b'$, all $1\bmod24$. The matrix with rows $\mathcal R_b$ and columns the prime factors of $H,K$ has the same property.
* Three further primes of $a$ have residues $23,13,17\bmod24$, one of each.
* For $i=2,\ldots,r$ there are further primes $t_{a,i}\mid a$ and $t_{b,i}\mid b'$, all $1\bmod24$. This last requirement is empty for $r=1$.

The indicator relations themselves follow by substitution: at $q\mid a$, $H=-b^2$ and $G=b^2$ modulo $q$, and at $q\mid b'$, $H=K=a^2$.

## 2. Statement for one prime and for any fixed number of primes

Let $n=p_1\cdots p_r$ be a product of distinct primes outside $6ab'PMHKg$. These primes are ordered labels for the proof. Fix arbitrary unit residues for the $p_i$ modulo $24$. Also fix any pattern of mutual Legendre symbols $(p_i/p_j)$ consistent with reciprocity.

**Theorem.** There is an assignment of all the bits $[p_i]_q$ at the primes $q\mid ab'PMHKg$ such that every prime tuple in these classes has
$$
 \operatorname{Sel}_2(E_n)=\langle R_0,R_1,\alpha\rangle,\qquad
 \dim\operatorname{Sel}_2(E_n)=3,
$$
where
$$
 A=nUK,\qquad B=nVG,\qquad A-B=nH^2,\qquad
 E_n:Y^2=X(X+A)(X+B).
$$
In the coordinates $(c,d)=(X,X+A)$ modulo squares the two root images and the normalized covering are
$$
 R_0=(AB,A),\qquad R_1=(-A,A(A-B)),\qquad
 \alpha=(-GK,HK).
$$
Indeed $\alpha=R_0\cdot(-UV,nUH)$ in the square-class group. Thus the covering class is in this Selmer group. Applying [Colliot-Thélène and Skorobogatov, Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6), with the low-corank BSD input used there, gives a rational point on the covering and an integer solution with nonzero last coordinate as in [the original descent](../conditional/SelmerDescent.md). The Selmer assertion itself does not require that external input.

Every prescribed finite pattern of these bits and mutual symbols is realizable by infinitely many tuples. Choose the $p_i$ successively by CRT and Dirichlet, using reciprocity for the orientation of the already chosen primes. The argument below actually works uniformly for each allowed mutual pattern.

## 3. Removing the first twisting prime

At any $p_i$, the two root images have valuation-parity vectors $(0,1),(1,0)$. They form a basis of the local Kummer image, so a pair of unit classes is locally admissible there exactly when both entries are squares.

Using $R_0,R_1$, clear both valuation bits at $p_1$. This gives a direct sum of their two-dimensional span and a normalized space $W$ of pairs supported on $-1,2,3,p_2,\ldots,p_r$ and the slope primes. For such pairs the condition at $p_1$ may be omitted. In fact pair a candidate passing all other local tests against each of the two root images under the Hilbert pairing
$$
 ((c,d),(c',d'))_v=(c,d')_v(d,c')_v ,
$$
here in multiplicative notation. All places other than $p_1$ contribute $+1$ by isotropy, proved for example by the Steinberg calculation in [Projection.md](Projection.md). The local pairings at $p_1$ are precisely the two unit residue symbols of $c,d$, because the root valuations form the indicated basis. Reciprocity forces both signs positive.

This removal is useful when comparing different choices of $p_1$. The normalized space is now described on the **same formal coordinates** for each choice. At places $p_i$ with $i>1$ the conditions on these coordinates depend only on the assigned bits, mutual symbols and residues modulo $24$. To see this, use the two explicit root images as a local basis, and determine their unit bits after removing the known powers of $p_i$. The other primes and all the slope factors have specified characters there by reciprocity. At $2,3$ the local class of $n$ is fixed, and twisting by a local square preserves both Kummer coordinates. Thus changing a single bit $[p_1]_q$ at a linear factor changes only the test at that $q$.

## 4. Initial choices and persistence of the covering

For $i>1$, prescribe $[p_i]_q=0$ at the two matrix row sets and the three additional primes congruent to $23,13,17\bmod24$. At $t_{a,j},t_{b,j}$ prescribe $[p_i]_q=[i=j]$. The remaining linear-prime bits of $p_i$ may be fixed arbitrarily. At the three quadratic groups choose the bits for each $p_i$, $i>1$, so that
$$
 (KH/p_i)=(-GH/p_i)=1 .
$$
For instance impose $(H/p_i)=(K/p_i)=1$ and $(g/p_i)=(-1/p_i)$. These choices are possible because the three disjoint groups are nonempty squarefree products, and reciprocity translates the desired characters into one parity condition per group.

At the quadratic groups prescribe the remaining bit of $p_1$ at each $q$ by
$$
 (n/q)=(V/q)\quad(q\mid K),\qquad
 (n/q)=(U/q)\quad(q\mid gH).
$$
Leave the linear-prime bits of $p_1$ unrestricted. Then $\alpha$ is in $W$ for **every** assignment of those linear bits.

Here are the local checks. At $p_i$ for $i>1$, the two coordinates of $\alpha$ are square units by the two prescribed identities. At a prime of $K$ the $A$-side test is that $(c/d)(-n)$ be square, which here is $-2nV$ modulo squares because $G=8V$ and $H=-4b^2$ modulo $K$. At a prime of $g$ the $B$-side test is that $dn$ be square, here $-2nU$ because $K=-8U$ and $H=4a^2$ modulo $G$. In both cases $-2$ is a square since the prime divides a primitive norm from $\mathbf Q(\sqrt{-2})$. At a prime of $H$, $-A$ is square by $K=4b^2$ and the assigned signs, and $c=-GK$ is square by $G=4a^2$ and $-1$ square.

At $a,P$ the unit ratio $c/d=-G/H$ reduces respectively to $1,-1$. At $b',M$ the unit $d=HK$ reduces to $a^4,-4b^4$. These tests all pass. At $3$, $v_3(B)=3$, the first coordinate has even valuation and $d$ is a square unit. At $2$, $A$ is odd and $128\mid B$, and $\alpha$ has classes $(5,1)$ because $G\equiv3$ and $H\equiv K\equiv1\bmod8$. They are realized by $X=5/4$, since $5+4A\equiv1\bmod8$ and $5+4B\equiv5\bmod8$. At infinity $d>0$, as required. All other places except $p_1$ have good reduction with unit coordinates. Section 3 now gives the missing condition at $p_1$.

## 5. Switching one bit drops one dimension

At any $q\mid aP$ all candidates satisfy $\nu_q(c)=\nu_q(d)=i$, and the remaining test is
$$
 (c/d)(-n)^i\text{ is a square at }q.
$$
At any $q\mid b'M$ one has $\nu_q(d)=0$, $i=\nu_q(c)$, and the remaining test is that $dn^i$ be square. These are the odd-valuation cases of [Projection.md](Projection.md). Changing $[p_1]_q$ toggles the corresponding linear test exactly by the bit $i$.

If some $y$ in the current normalized space $W$ has $i(y)=1$, flip this one bit and call the new space $W'$. Then
$$
 W'=W\cap\ker i. \tag{9}
$$
Indeed, realize the two assignments by keeping $p_2,\ldots,p_r$ fixed and selecting two different first primes with the prescribed mutual symbols. For any $x\in W'$ the Hilbert pairing with $y$ is trivial away from $q$. At unchanged bad places the local Kummer images coincide. At both possible first primes the two normalized coordinate pairs consist of units. All other good places also have unit pairs. At $q$ the pairing is $(-1)^{i(x)i(y)}$. On the $A$ side this follows by writing it as the product of the residue signs of $c_x/d_x$ to the power $i(y)$ and $c_y/d_y$ to the power $i(x)$, using the odd-prime Hilbert formula. On the $B$ side use $d_x,d_y$ in the same way. The old and new tests differ by one bit, giving the asserted product. Reciprocity therefore gives $i(x)=0$. On this kernel the old and new local tests agree, proving both inclusions in (9).

Repeat whenever a linear prime has a nonzero valuation on the current space. Every step reduces its dimension by one and preserves $\alpha$. In particular, **the special rows need no prescribed final value of $[p_1]_q$**. Their own valuation bits are eliminated by exactly the same operation as all other linear-prime bits. At termination every normalized element has zero valuations at every prime of $ab'PM$.

## 6. Computing the terminal space

The local rules at $K,g,H$ give
$$
 c=C K_1 g_1,\qquad d=D K_1 H_1,
$$
where $K_1,g_1,H_1$ are products of subsets of the corresponding prime factors. The constant $C$ is supported on $-1,2,3,p_2,\ldots,p_r$, and $D$ on $p_2,\ldots,p_r$. Indeed $d$ is positive at infinity, has even valuation at $3$ by the $B$-side rule, and has even valuation at $2$ since $A$ is odd and $B$ even. For the latter, an integral $X$ with $X+A$ even gives two other unit factors, while negative valuation forces every valuation even. The root values give the same conclusion.

At the $\mathcal R_a$ rows the unit ratio is $CDg_1H_1$ modulo squares, and the constant part is square by the choices of $[p_i]_q$, $i>1$. At $\mathcal R_b$ the unit $d=DK_1H_1$ has square constant part as well. The two matrix hypotheses therefore force
$$
 c=C K^x g^y,\qquad d=D K^x H^w .
$$
At $t_{b,i}$ the two factors $K,H$ are squares modulo the row prime. Thus each $p_i$-exponent in $D$ vanishes. At $t_{a,i}$ the factors $g,H$ are squares, so the $p_i$-exponents in $C$ vanish too. These assertions use only $i>1$.

At the three additional primes of $a$ the ratio condition is that $C(-1)^w$ be square, since $g$ specializes to $b^2/9$ and $H$ to $-b^2$. The nonsquare bits on $(-1,2,3)$ are respectively $(1,0,0),(0,1,0),(0,0,1)$ for residues $23,13,17\bmod24$. Consequently $C=(-1)^w$. Finally $P,M\equiv5\bmod8$ and all their prime factors are $1\bmod4$, so each contains a prime $5\bmod8$. At such a prime of $P$, $g,H$ both have class $2$, giving $y=w$. At such a prime of $M$, $K,H$ both have class $2$, giving $x=w$.

The terminal space therefore consists precisely of the identity and $(-Kg,KH)=\alpha$ in square classes. They are distinct by squarefreeness and $g>1$. Restoring the two cleared root images proves the theorem.

## 7. Counting consequence with disjoint supports

For a fixed $r$ suppose one has a sequence of finite collections of slopes as above. Within each collection the supports outside $2,3$ are pairwise disjoint. Write $m$ for the number of slopes and $s$ for an upper bound for each support size. If along the sequence
$$
 m\,2^{-rs}\longrightarrow\infty, \tag{10}
$$
then the conclusion of the theorem holds for relative density one among squarefree integers with exactly $r$ prime factors, discarding the primes of $290$. This is a counting implication, with the slope construction as an input.

For each fixed collection assign labels to the $r$ distinct prime factors in all $r!$ orders. For ordered tuples of primes of product at most $Y$, their residues modulo any fixed modulus are asymptotically independent uniform unit residues. Here is a direct argument. The number $A_k(Y)$ of ordered distinct prime tuples of length $k\ge1$ is
$$
 A_k(Y)\asymp_k \frac{Y}{\log Y}(\log\log Y)^{k-1}.
$$
For the upper bound designate a largest prime and sum the prime-counting upper bound over products $d\le Y^{(k-1)/k}$ of the others, using the harmonic prime sum. For the lower bound take the first $k-1$ primes at most $Y^{1/(3(k-1))}$ and the last between $Y/(2d)$ and $Y/d$. The prime number theorem is uniform in this range since the lower endpoint tends to infinity. In the harmonic sum repeated primes lose two powers of $\log\log Y$ by convergence of $\sum_p p^{-2}$. The case $k=1$ is the prime number theorem. In particular $A_{k-1}(Y)=o(A_k(Y))$, with $A_0=1$.

Fixing all but one prime and writing $T=Y/d$, the count of the remaining prime in any prescribed unit residue differs from $1/\varphi$ of the unrestricted count by at most $\eta\pi(T)+O_{\eta,r}(1)$ for any $\eta>0$, by the prime number theorem in arithmetic progressions for the fixed modulus. Omitting the already used primes contributes only a bounded error. Summing this over the other tuples gives $O(\eta A_r(Y))+O_{\eta,r}(A_{r-1}(Y))$, since $\sum\pi(T)$ differs from the unrestricted distinct-tuple count by $O_r(A_{r-1}(Y))$. This estimate also holds with arbitrary residue restrictions on the other coordinates. Apply it in each coordinate and then let $\eta$ tend to zero. Tuples involving a fixed excluded prime have negligible count by the same estimate for $A_{r-1}$.

Now condition on the residues modulo $24$ and **enumerate** the at most $2^{\binom r2}$ possible mutual Legendre patterns. For each such pattern the theorem selects one successful assignment at every slope. Under the unconditional distribution of the slope bits given the residues modulo $24$, the probability of missing all selected assignments for this one pattern is at most $(1-2^{-rs})^m$, by CRT and disjoint supports. If a tuple fails, it must miss all assignments for its actual mutual pattern. A union bound over the enumerated patterns gives
$$
 \limsup_{Y\to\infty}\Pr(\text{no successful slope in the collection})
 \ \le\ 2^{\binom r2}\exp(-m\,2^{-rs}).
$$
No independence between the mutual symbols and the slope bits is assumed. Each unordered integer occurs with exactly $r!$ labelings, and failure to admit any point implies failure under every labeling. The limit in $Y$ is taken for a fixed collection before using (10).

For the extraction scale $L=\log\log X$, $m=\lfloor(\log X)^{D/2}\rfloor$, $s\le180L+O_r(1)$, condition (10) follows when $D>360r\log2$. For arbitrary fixed $r$ one can take $D$ larger as a function of $r$ provided the analytic construction allows this fixed choice. This deduction does not give a uniform estimate in $r$, a density statement over all squarefree integers, or a solution for any specified exceptional coefficient.

## 8. A sharper count without dedicated extra rows

One can instead keep all the original matrix rows and omit the last bullet of Section 1. Call the two matrices $E_a,E_b$ with row counts $m_a,m_b$. In addition to the specified kernel property, assume
$$
 m_a-\operatorname{rank}E_a\ge r-1,\qquad
 m_b-\operatorname{rank}E_b\ge r-1. \tag{11}
$$
The three separate primes $23,13,17\bmod24$ of $a$ are still used. For each fixed choice of residues modulo $24$ and enumeration of mutual symbols, a fraction at least
$$
                      2^{-s-2r-2} \tag{12}
$$
of **all** assignments of the $r$ twisting primes' slope bits works, where $s$ is the total number of slope primes outside $2,3$. This improves the cost for large $r$.

To prove this, first assign the bits for $p_2,\ldots,p_r$ independently and uniformly. At the quadratic groups the two conditions $(KH/p_i)=(-GH/p_i)=1$ have probability $1/4$ independently for each $i>1$. They involve two independent parity tests because $K,g$ are nonempty and disjoint from each other and from $H$.

At the two row sets let $P_a,P_b$ denote the matrices of the new columns $([p_i]_q)_{i>1}$. Require these columns to be independent modulo the column space of $E_a,E_b$ respectively. For each group, if the quotient dimension is $d$, the probability is
$$
 \prod_{j=0}^{r-2}(1-2^{j-d})\ge \prod_{k=1}^\infty(1-2^{-k})\ge9/32>1/4 .
$$
The last bound follows by taking the first two factors exactly and bounding the tail from below by $1-\sum_{k\ge3}2^{-k}$. The two row events are independent of each other and of the quadratic events. The three distinct additional primes of $a$ have no constraints on the new bits.

Now choose the bits for $p_1$ on the quadratic groups and switch its linear bits as in Sections 4–5. In the terminal representation of Section 6, write $u,v$ for the exponent vectors of $p_2,\ldots,p_r$ in $C,D$ respectively. If $z_a,z_b$ are the corresponding subset vectors for $(H,g)$ and $(H,K)$ in the order of the columns, the local equations on the two row sets read
$$
 E_a z_a+P_a(u+v)=0,\qquad E_b z_b+P_b v=0.
$$
Independence modulo the old column spaces forces $v=0$ and $u+v=0$. The kernel hypotheses then force uniform exponents in $H,g,K$. Section 6 applies to the three separate rows and $P,M$ without any further choices of $p_i$ for $i>1$. There is at least one successful assignment of the $s$ first-prime bits for each of these initial choices. Multiplying the three lower bounds $4^{-(r-1)},1/16,2^{-s}$ gives (12).

Accordingly the upper bound of Section 7 becomes
$$
 2^{\binom r2}\exp\!\big(-m\,2^{-s-2r-2}\big).
$$
For fixed $r$, the same extraction scale now works for any fixed $D>360\log2$. For the two sets of $2\lceil30L\rceil$ rows each, (11) holds for all large $X$ if the number of non-row, nonfixed prime factors of the full product is at most $55L$. Indeed both column counts are then at most $55L$. The tail argument in [DisjointSupports.md, Section 2](DisjointSupports.md) with $55$ in place of $60$ gives the exponent $(12+10-55\log2)/2<-8$ and still loses less than any fixed inverse power of $L$. Here the three separate rows are fixed in the congruence construction and outside the two matrix sets. This sharpening still takes the limit in the counting variable for fixed $r$ and a fixed slope collection.
