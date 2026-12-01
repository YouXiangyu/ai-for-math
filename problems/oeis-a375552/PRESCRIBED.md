# Which primes occur as least concatenation witnesses?

Assume the two-linear-form case of Dickson’s conjecture. Then **every prime other than 2 and 5 is the least witness for some prime input** in OEIS A375553. This argument concerns the image of the sequence. The separate Lean file A375552Dickson.lean verifies conditional injectivity and unbounded positive least witnesses. The argument below for each prescribed prime has been checked mathematically and is not part of that Lean certificate.

Write \(D_v=10^{\operatorname{digits}(v)}\) and \(F_v(X)=D_v X+(D_v+1)v\). For a prime input \(p\), the decimal concatenation of \(p+v\) and \(v\) is \(F_v(p)\). Fix a target prime \(q\notin\{2,5\}\). The goal is to make \(p\) and \(F_q(p)\) both prime while forcing \(F_v(p)\) composite for every smaller prime \(v\).

For every prime \(v<q\) other than 2 and 5, choose a distinct auxiliary prime \(\ell_v\) which divides none of
\[
10,\quad (D_v+1)v,\quad
D_v(D_q+1)q-D_q(D_v+1)v.
\]
Such primes exist. The last integer is positive because
\[
v < v + v/D_v < v+1 \le q < q + q/D_q.
\]
Modulo \(\ell_v\), the affine form \(F_v\) has exactly one root \(u_v\). The choice of \(\ell_v\) ensures that this root is nonzero and is not a root of \(F_q\). Indeed, simultaneous roots would make the displayed determinant vanish modulo \(\ell_v\).

The Chinese remainder theorem gives an arithmetic progression \(p=Mt+b\) with \(p\equiv 1\pmod{10}\) and \(p\equiv u_v\pmod{\ell_v}\), where \(M=10\prod_v\ell_v\). Choose the representative \(b\) sufficiently large that \(F_v(b)>\ell_v\) for each auxiliary prime. Every \(F_v(Mt+b)\) with that index is composite for \(t\ge0\). The smaller candidates 2 and 5 also fail because their concatenations are larger multiples of their final digit.

The two affine forms \(Mt+b\) and \(F_q(Mt+b)\) satisfy Dickson’s local condition. At 2 and 5 their residues are 1 and \(q\). At each \(\ell_v\) their residues are \(u_v\) and \(F_q(u_v)\), both nonzero. At any other prime both slopes are invertible and the two forms exclude at most two residues. That prime is at least 3, so a residue remains.

Dickson’s conjecture now gives a prime \(p\) on this progression with \(F_q(p)\) prime. All smaller prime candidates fail, proving that \(q\) is the least witness. Translating the progression gives arbitrarily large such inputs.

Together with the two prepended terms, all primes therefore occur conditionally in A375552. A separate issue remains for the registered Lean sequence. If an individual prime input has no witness, its least value is defined to be zero. Ruling out those failures is required to conclude that its range is *exactly* the primes.

The primary definitions are given by [OEIS A375552](https://oeis.org/A375552) and [OEIS A375553](https://oeis.org/A375553).
