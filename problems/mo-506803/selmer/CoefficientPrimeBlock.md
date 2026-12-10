# Eliminating the coefficient-prime coordinates at every fixed coefficient

Fix a positive squarefree $n$ coprime to $290$. On the Nakao pencil let $U=a(a+b),V=b(a-b), H=a^2-2ab-b^2,K=H+4b^2,G=4a^2-H$, and $A_0=UK,B_0=VG,A_0-B_0=H^2$. Use global Kummer pairs $(c,d)=(X,X+nA_0)$ modulo squares. The following choice is made using **only the already known prime divisors of $n$**, before generating the moving factors. It therefore does not ask for future prime factors to realize preassigned symbols.

## 1. The coefficient-prime block

Write $n=Np_1\cdots p_r$, with $N$ retaining a bounded finite set of exceptional primes if needed. Suppose $A_0,B_0,H$ are units at all $p_i$. Let $\epsilon_i=[-1]_{p_i}$, $m_i=[N]_{p_i}$, and use the nonsquare bit for an odd unit in brackets. Let $L$ have off-diagonal entries $[p_j]_{p_i}$ and diagonal entries equal to the sums of the off-diagonal entries in the same row.

Prescribe local slope classes at $p_i$ such that
$$
         [-GH]_{p_i}=[KH]_{p_i}=0,\qquad
         s_i=[UH]_{p_i}=1,\qquad t_i=[VH]_{p_i}
$$
where every $t_i$ will be chosen below. The normalized target $\alpha=(-GK,HK)$ has square entries there. At $p_i$ the two rational root images have valuation vectors $(0,1)$ and $(1,0)$, so they generate the full local image.

After recording all global prime exponents except those at the $p_i$, write
$$
       c=C\prod_i p_i^{x_i},\qquad d=D\prod_i p_i^{y_i},\qquad z_i=x_i+y_i .
$$
The local conditions on $(z,y)$ have coefficient matrix
$$
 \begin{pmatrix}
    L+\operatorname{diag}(\epsilon_i+m_i)&\operatorname{diag}(t_i)\\
    I&L+\operatorname{diag}(m_i)
 \end{pmatrix}. \tag{1}
$$
For detail, the root images are $(A_0B_0,nA_0)$ and $(-nA_0,A_0H^2)$. The exponents required on them are $y_i,x_i$. Equating the two unit bits gives the diagonal two-by-two block in the $(x_i,y_i)$ coordinates
$$
 \begin{pmatrix}\epsilon_i+m_i+s_i&s_i+t_i+\epsilon_i\\s_i&m_i+s_i\end{pmatrix},
$$
alongside the actions of $L$ on $x,y$. Here $[A_0]=s_i$ and $[B_0]=t_i+\epsilon_i$ because the two target tests have passed. The change $(x,y)\mapsto(x+y,y)$ conjugates the block to $\left(\begin{smallmatrix}\epsilon_i+m_i&t_i\\s_i&m_i\end{smallmatrix}\right)$. The resulting right sides are the bits of $CD,D$. This proves (1).

Using the second block row to eliminate $z$, it is enough to make
$$
       (L+\operatorname{diag}(\epsilon_i+m_i))(L+\operatorname{diag}(m_i))
                +\operatorname{diag}(t_i) \tag{2}
$$
invertible. For any fixed binary square matrix an arbitrary diagonal can always achieve this. Set its entries in order, keeping every leading principal determinant equal to one. At the next step the determinant is affine linear in the next diagonal bit with coefficient equal to the previous leading determinant, so exactly one choice works. This also covers $r=0$ with the empty matrix.

Consequently the entire list of $2r$ coefficient-prime exponents is uniquely determined by the outside square classes $C,D$. These exponents may be nonzero, but do not contribute independent Selmer dimensions. The choice of $t_i$ depends on $n$ and its known mutual Legendre symbols. It does not involve the other prime factors of the eventual slope.

## 2. Realizing all the prescribed bits on the negative base

Use
$$
        a=-(x^2+5y^2),\quad b=4y^2,\quad (x,y)=1
$$
as in [NegativeQuartics.md](../density/NegativeQuartics.md). On $y=1$, the reductions of $U,V,H,K,G$ have degrees $4,2,4,4,4$. At primes at least $18000$ their geometric roots are simple and disjoint between the five factors. Here $U=(x^2+5)(x^2+1)$, $V=-4(x^2+9)$, and the only exceptions for the three quartics' separability are among $2,3,7,17,113$. Pairwise disjointness follows by substitution at the three linear roots of $a/b$ and the identities for $H,K,G$, as in the linked note.

Expand the sixteen terms in
$$
 (1+\chi(-GH))(1+\chi(KH))(1-\chi(UH))(1+(-1)^{t_i}\chi(VH)).
$$
Off the excluded roots every nonconstant term is the quadratic character of a squarefree nonconstant polynomial after square factors are removed. The four indicators are independent over the geometric function field because of the respective unique factors $G,K,U,V$. Over all fifteen nonconstant terms, the sum of their degrees minus one is
$$
           8(4+4+4+2)+8\cdot4-15=129 .
$$
By the Weil bound and deleting at most eighteen roots, the sum on permissible residues is at least $p-129\sqrt p-288>0$ for $p\ge18000$. Thus both choices of $t_i$ are available with $s_i=1$.

Checking all primes from $7$ through $17999$, excluding $29$, the exact set for which these two ordinary choices are not both available is
$$
            7,11,13,17,19,23,31,37,41,59,61,79,89,97 .
$$
The [verifier](verify_coefficient_block.py) checks this by finite-field arithmetic and independently validates the matrix identity and diagonal construction. Put the prime factors of $n$ from this list or from $\{3\}$ in $N$. At these primes use the previously established local residues without demanding (1). At all other coefficient primes use the two bit choices proved above. The prime exponents at the at most fifteen factors of $N$ can still be kept explicitly.

The small conditions are compatible with the three positive aggregate Jacobi signs of the negative base. At $3$ keep $x\equiv13,\ y\equiv1\bmod27$. At $7$ one can keep $x=1,y=0\bmod7$. At the other exceptional factors of $n$ use the ordinary good residues in the linked note. After all odd coefficient primes are fixed, choose the parity of $y/2\bmod2$ as in that proof, so the three aggregate Jacobi signs are positive. No condition on the chosen $t_i$ beyond its definition is required. If any further fixed precision or cutoff asks for solubility at primes outside $n$, then for $p\ge23$ one can demand $y=1$ and avoid all the at most eighteen finite roots. At the remaining small primes keep the original local choices. All these prescriptions use CRT on primitive residue pairs.

## 3. Consequence and outstanding issue

On any resulting slope an odd prime outside $2n$ dividing the moving discriminant $A_0B_0H$ contributes at most one independent valuation bit to a global Kummer pair. Indeed at an $A$ collision the two parities agree, at a $B$ collision the second is even, and at an $H$ collision the first is even. At a good prime both are even. Thus the full Selmer space injects into the outside-coordinate space obtained by retaining at most one bit per moving prime, two bits per exceptional coefficient prime, and the dyadic and sign bits. Injectivity follows from (1) for the ratio of two global classes with the same outside coordinates. Ordinary primes of $n$ never appear as free coordinates in this bound.

This directly handles an unbounded number of given prime factors of $n$. It does not ensure that the target passes at the prime divisors of $H,K,G$ outside $n$, nor specify the symbols of individual moving factors. A joint bounded result with the existing six-place sieve is proved in [JointSixBound.md](JointSixBound.md).
