# Dominant maps between different coefficient surfaces

Write $X_j$ for the smooth projective quartic $A^4+B^4+C^4=2j^2D^4$, with $j>0$ rational.

**Proposition.** Let $K$ be a subfield of $\mathbf R$, and let $m,n$ be positive rationals. A dominant rational $K$-map from $X_m$ to $X_n$ exists if and only if $\sqrt{n/m}\in K$. When the condition holds, the surfaces are isomorphic over $K$.

More generally, a dominant rational $K$-map from a finite nonempty product $\prod_i X_{m_i}$ to $X_n$ exists if and only if $\sqrt{n/m_i}\in K$ for at least one $i$. In particular, distinct positive squarefree coefficients admit no such transfer over $\mathbf Q$ or over a number field of odd degree. This applies to maps of arbitrary degree, without choosing an elliptic fibration.

## The scale of a differential

Put $F_j=A^4+B^4+C^4-2j^2D^4$ and choose the holomorphic two-form $\eta_j=\operatorname{Res}(\Omega/F_j)$, with the same standard homogeneous volume form $\Omega$ for every $j$. This residue generates $H^0(X_j,\Omega^2)$ over the field of definition. Write $s=\sqrt{n/m}>0$. The real isomorphism
$$
 i:X_n\longrightarrow X_m,\qquad [A:B:C:D]\longmapsto[A:B:C:sD]
$$
satisfies $F_m\circ i=F_n$ and $i^*\Omega=s\Omega$, so $i^*\eta_m=s\eta_n$.

Over $\mathbf C$ all of these surfaces are isomorphic to the Fermat quartic. Its geometric Picard number is 20. Hence its rational transcendental cohomology $T$, the orthogonal complement of divisor classes in $H^2(X_n,\mathbf Q)$, has rank two and $T_{\mathbf C}=H^{2,0}\oplus H^{0,2}$. In particular any rational Hodge endomorphism of $T$ acting on $H^{2,0}$ by a real scalar $\lambda$ acts on $H^{0,2}$ by the same scalar. Its matrix is $\lambda I$ in a rational basis, so $\lambda\in\mathbf Q$. [Schütt, Arithmetic of K3 surfaces, Example 5](https://arxiv.org/abs/0808.1061)

For a dominant rational $K$-map $f:X_m\dashrightarrow X_n$, one has $f^*\eta_n=r\eta_m$ for some $r\in K^\times$. Indeed pullback gives a regular form on a smooth projective model of the graph, and holomorphic forms on a smooth projective variety are birational invariants in characteristic zero. The graph also induces a rational Hodge pullback. For the self-map $f\circ i$ it preserves $T$ because its complexification preserves the two Hodge lines spanning $T_{\mathbf C}$. It acts on $H^{2,0}$ by $rs\in\mathbf R$. The preceding observation gives $rs\in\mathbf Q^\times$, so $s\in K$. Conversely $i^{-1}$ is defined over $K$ if $s\in K$.

## Several input surfaces

A holomorphic two-form on the product is a sum of forms from the individual surfaces, since each K3 has no holomorphic one-forms. Thus any dominant rational $K$-map $g:\prod_i X_{m_i}\dashrightarrow X_n$ satisfies
$$
             g^*\eta_n=\sum_i r_i\,\operatorname{pr}_i^*\eta_{m_i},\qquad r_i\in K,
$$
and at least one coefficient is nonzero by generic smoothness. For such an $i$, fix general complex points in all other factors. Restriction gives a rational map $f_i:X_{m_i,\mathbf C}\dashrightarrow X_{n,\mathbf C}$ with $f_i^*\eta_n=r_i\eta_{m_i}$. This restricted map is dominant because its pullback of the two-form is nonzero. Although the chosen slice need only be defined over $\mathbf C$, the graph of the resulting complex self-map of $X_{n,\mathbf C}$ still acts rationally on Betti cohomology. The scalar $r_i\sqrt{n/m_i}$ is real and therefore rational. This proves necessity. Projection followed by an isomorphism proves sufficiency. Every odd-degree number field has a real embedding and contains no quadratic subfield, which gives the asserted consequence.

A rule defined only on selected rational points, a map with one-dimensional image, and a specialization argument need separate analysis. The conjecture on existence of rational points on $X_n$ remains open.
