# Replacing one prime by an odd block in a full two-descent

The following result applies to all smooth fibres of the diagonal quartic pencil, including the [slope-three family](composite.md). It is an equality of Selmer dimensions and does not assume either twist has rational points on a chosen covering.

## Statement and quantifiers

Let $A,B$ be distinct nonzero integers and $N$ a positive square-free integer. For a positive integer $t$ put
$$
              E_t:\quad Y^2=X(X+tA)(X+tB).
$$
Let $S$ contain $\infty$, $2$, and the primes dividing $NAB(A-B)$, with any further finite set of places allowed. Fix any prime $q\notin S$. For **every** odd integer $r\ge1$, take **any** distinct primes $p_1,\dots,p_r\notin S$ such that $p_i/q$ is a square in $\mathbf Q_v$ for every $i$ and every $v\in S$. One of the $p_i$ may equal $q$. Set
$$
             t_0=Nq,\qquad t_1=N\prod_{i=1}^r p_i .
$$
Write $[x]_p$ for the nonsquare bit at the odd prime $p$ when $x$ is a $p$-unit. Define
$$
 \varepsilon=[-1]_q,\quad a=[NA]_q,\quad b=[NB]_q,\quad c=[N(A-B)]_q,\qquad
 M=\begin{pmatrix}\varepsilon+a&a+b\\a+c&a\end{pmatrix}
$$
over $\mathbf F_2$. Let $L_{ij}=[p_j]_{p_i}$ for $i\ne j$ and $L_{ii}=\sum_{j\ne i}L_{ij}$. Set $V=\{x\in\mathbf F_2^r:\sum_i x_i=0\}$.

**Replacement lemma.** Under the above hypotheses,
$$
 \operatorname{Sel}_2(E_{t_1})\ \simeq\
 \operatorname{Sel}_2(E_{t_0})\ \oplus\
 \ker\left((L|_V)\otimes I_2+I_V\otimes M\right).                 \tag{1}
$$
Here the identifications use the two Kummer coordinates $X,X+tA$ and the fixed square-class generators at $S$. The first summand replaces $q$ by $\prod p_i$ in each coordinate. Projection to the first summand takes the parity of each set of exponents of the $p_i$ as the corresponding exponent of $q$.

For any nonzero signed $S$-units $u,v$ and fixed exponents $e,f\in\{0,1\}$, the class $(u t^e,v t^f)$ belongs to the Selmer group for $t=t_0$ if and only if it belongs for $t=t_1$. In the quartic pencil take
$$
 U=l(l+j),\quad V_0=j(l-j),\quad H=l^2-2lj-j^2,\quad
 K=l^2-2lj+3j^2,\quad G=3l^2+2lj+j^2
$$
at slope $l/j$, in lowest terms, $j>0,\ l\ne0,\pm j$. The choices $A=UK,\ B=V_0G$ have $A-B=H^2$ and the distinguished class is $(-UV_0,tUH)$. All required constant factors are supported on $S$.

## Proof

At primes outside $S$ and the prime divisors of $t$, the local image is precisely the unit pairs by good reduction and the elementary argument in [the slope-three calculation](composite.md). Write the general pair for $t_1$ as
$$
       \left(\alpha\prod p_i^{x_i},\ \beta\prod p_i^{y_i}\right)
$$
for signed square-free $S$-units $\alpha,\beta$. For every such unit $z$, reciprocity gives $[z]_{p_i}=[z]_q$ for all $i$. Indeed equality of the $2$-adic unit classes gives equality modulo $8$, which handles $-1$, $2$ and the reciprocity signs; at an odd finite place of $S$ the given local square condition handles its residue symbol. This does not require $q$ and the $p_i$ to be congruent modulo every prime in $S$.

At $p_i$ the local image has dimension two. The rational two-torsion points with $X=0$ and $X=-t_1A$ give respectively
$$
                  (AB,t_1 A),\qquad (-t_1 A,A(A-B)).
$$
Their valuation vectors are $(0,1),(1,0)$, so they are a basis. The required exponents on them are $y_i,x_i$. Equating the two remaining unit bits yields
$$
 \binom{(Lx)_i}{(Ly)_i}+
 M\binom{x_i}{y_i}=\binom{[\alpha]_q}{[\beta]_q}.                \tag{2}
$$
For example the first torsion vector contributes unit bits $(a+b,a+\sum_{j\ne i}L_{ij})$, and the second contributes $(\varepsilon+a+\sum_{j\ne i}L_{ij},a+c)$. These give exactly (2) after moving the off-diagonal terms from the candidate pair.

All the $p_i$ have the same residue modulo $4$, so $L+L^\mathsf T=\varepsilon(I+J)$ with $J$ the all-ones matrix. The row sums vanish by definition and the column sums also vanish since $r$ is odd. The constant line and $V$ are complementary invariant spaces. Splitting $x=\xi\mathbf1+x'$ and $y=\eta\mathbf1+y'$ with $x',y'\in V$, the constant equation becomes
$$
                 M(\xi,\eta)^\mathsf T=([\alpha]_q,[\beta]_q)^\mathsf T.
$$
This is the equation at the single prime $q$ for $t_0$. The residual equations are exactly the kernel in (1).

At all places of $S$, the ratio $t_1/t_0$ is a square since it is the product of the $p_i/q$ times $q^{r-1}$. The corresponding local change of variables scales $X$ by that square and preserves both Kummer classes. Moreover the residual products indexed by $x',y'$ are squares at these places by even parity. Thus the remaining equations involve only the constant block and are exactly those for $t_0$. This proves (1). The indicated classes $(u t^e,v t^f)$ have constant exponents, establishing the membership equivalence. $\square$

## When can the excess dimension be made zero?

**Corollary.** For every $N,A,B,S,q$ as above and every odd $r\ge1$, infinitely many choices of the $r$ distinct replacement primes make the second summand of (1) zero. They can all exceed any prescribed bound.

**Proof.** Prescribe all $p_i$ to be congruent to $q$ modulo $8$ and at every odd prime of $S$. For any desired pattern $L_{ij}$ for $i<j$, choose $p_j$ successively in an appropriate nonzero residue class at each preceding $p_i$. The Chinese remainder theorem and Dirichlet's theorem supply infinitely many primes at each stage. The opposite entries are forced by quadratic reciprocity, which is the only restriction on the off-diagonal pattern.

It suffices to choose $L$ such that $L|_V$ and $M$ have disjoint spectra over an algebraic closure of $\mathbf F_2$, as is seen by triangularizing each matrix separately. Put $\delta=\det M$.

- If $\varepsilon=0$, then $M$ has just the eigenvalue $\delta$, possibly repeated with a Jordan block. Set all off-diagonal entries of $L$ equal to $1+\delta$. Its diagonal is zero since $r$ is odd. On $V$ it is the complementary scalar $1+\delta$.
- If $\varepsilon=1$ and $\delta=1$, the characteristic polynomial of $M$ is $T^2+T+1$. Set $L_{ij}=1$ exactly for $i<j$ among the off-diagonal entries. Then $L$ is upper triangular with eigenvalues in $\mathbf F_2$.
- If $\varepsilon=1$ and $\delta=0$, the eigenvalues of $M$ are $0,1$. Choose the cyclic pattern $L_{ij}=1$ for $1\le j-i\bmod r\le(r-1)/2$. The [cyclic polynomial argument](composite.md) proves that $L|_V$ has no zero eigenvalue. It has no eigenvalue one either, since on $V$ one has $L+I=L^\mathsf T$ and the latter is invertible there.

For $r=1$ the complementary space is zero regardless of the choice. This proves the corollary. $\square$

## Reverse compression and its boundary

For **given** primes satisfying the hypotheses, the reverse computation does not require a prior solution at $t_0$. If $e_0$ is the dimension of the explicit residual kernel, then
$$
           \dim\operatorname{Sel}_2(E_{t_0})
             =\dim\operatorname{Sel}_2(E_{t_1})-e_0 .
$$
If the distinguished class is locally soluble at $t_1$ and the right-hand side is at most three, [Colliot-Thélène and Skorobogatov, Corollary 1.3(ii)](https://arxiv.org/pdf/2612.02859#page=6) gives a rational point on the covering at $t_0$. If $p_1=q$, this removes the other $r-1$ factors of the given multiplier. The exact dimension identity does not on its own identify the rational Kummer subgroups or Tate–Shafarevich groups of the two curves. A single rational point upstairs without a Selmer bound is therefore insufficient for this argument. In the other direction, adding an eligible block cannot lower the original Selmer dimension.

The weaker requirement that the **whole** multiplier be a square at the old places does not force the same dimension inequality. At slope three let
$$
 R=11\cdot107\cdot131=154187,\qquad
 h=2267\cdot2963\cdot3491\cdot4019.
$$
Every listed prime is $11$ modulo $24$ and is a nonsquare modulo $17$. The number $h$ is a square in each of $\mathbf R,\mathbf Q_2,\mathbf Q_3,\mathbf Q_{17},\mathbf Q_{11},\mathbf Q_{107},\mathbf Q_{131}$. Yet the matrices $L$ of [the exact slope-three formula](composite.md) have rows
$$
 \begin{array}{c|c}
  R & Rh\\\hline
  011&0110000\\
  011&0111111\\
  000&0001010\\
     &1001101\\
     &1010110\\
     &1001011\\
     &1010101
 \end{array}
$$
in the indicated prime order, with ranks $1$ and $6$. Thus the dimensions are five at $R$ and three at $Rh$. In particular, merely imposing the aggregate square condition can hide a drop in dimension on passing to the larger coefficient. This example does not assert that $R$ lacks a solution.

[verify_replacement.py](verify_replacement.py) rechecks the example, all reciprocity patterns through size five for both possible signs and all matrices of the specified form, and the zero-excess constructions through odd size $35$. The proofs above hold without an upper bound on $r$.
