# A classical analytic certificate for the coefficient 1187

At the Nakao slope $3$ the Jacobian for $n=1187$ is isomorphic over $\mathbf Q$ to
$$
 E:\quad y^2=x(x+18n)(x+17n).
$$
The scale change from the model with shifts $72n,68n$ divides the coordinates by 4 and 8. A direct finite calculation gives full two-Selmer order 8 and places the quartic covering class in that group. This specific fibre also has a proof of rank one using classical modularity and Gross–Zagier–Kolyvagin. In particular the existence conclusion for this coefficient is independent of the more recent low-Selmer-corank input used in the full interval calculation. [Two-descent checker](audit.py) · [rigorous derivative checker](analytic1187.py)

## Conductor and sign

For the base curve $E_{-1}:y^2=x(x-18)(x-17)$, replacing $x$ by $x+12$ gives integral coefficients $[0,1,0,-102,360]$. Its conductor is $N_0=1632=2^5\cdot3\cdot17$. This is the entry $\mathtt{1632\,l\,1}$ in [Cremona's curve table](https://github.com/JohnCremona/ecdata/blob/master/allcurves/allcurves.00000-09999). Alternatively the conductor can be reproduced by applying PARI's exact Tate algorithm to these five coefficients.

Let $f_0$ be the normalized weight-two newform of $E_{-1}$, and $W_0$ its root number. The Fricke eigenvalue for the weight-two slash operator is $-W_0$. The corresponding functional equation evaluated at $i/\sqrt{N_0}$ gives $f_0(i/\sqrt{N_0})=W_0 f_0(i/\sqrt{N_0})$. Direct interval evaluation of its first 200 Fourier terms, including the remaining tail, puts this real value strictly between 3 and 4. Hence $W_0=+1$.

The fundamental discriminant $d=-1187$ is coprime to $N_0$, and the quadratic twist by $d$ gives $E$. The conductor and sign formulas give
$$
 N=N_0\,1187^2=2299437408,\qquad W=W_0\chi_d(-N_0)=-1 .
$$
The four factors at $-1,2,3,17$ of the last symbol are respectively $-1,-1,+1,-1$, with the factor at 2 occurring five times. [Quadratic twist conductor and sign formulas](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.643.pdf#page=4)

## A certified derivative interval

Put $c=2\pi/\sqrt N$ and $E_1(z)=\int_z^\infty e^{-t}\,dt/t$. The derivative formula at root number $-1$ is
$$
             L'(E,1)=2\sum_{m=1}^{\infty}\frac{a_m}{m}E_1(cm).
$$
The normalization here is the central point $s=1$. It follows from the Mellin transform of the weight-two newform and its Fricke symmetry. [Sage reference, deriv_at1](https://doc.sagemath.org/html/en/reference/arithmetic_curves/sage/schemes/elliptic_curves/lseries_ell.html)

The checker computes $a_p=-\sum_x(\frac{x(x+18n)(x+17n)}p)$ by elementary residue counts at odd good primes. The same count on the minimal nodal models gives the multiplicative traces at 3 and 17. The additive trace is zero at 2 and 1187. The good-prime recursion is $a_{p^j}=a_pa_{p^{j-1}}-p a_{p^{j-2}}$. At a bad prime the coefficients are powers of $a_p$, and coefficients on coprime indices multiply. For the short base-curve computation use $n=-1$ and omit the prime 1187 from the bad set.

The following bounds control all truncations.

* Hasse's bound and the Euler factors imply $|a_m|\le d(m)\sqrt m\le2m$. For $M=65536$, using $E_1(x)\le e^{-x}/x$, the absolute tail after $M$ in the derivative is at most $4 e^{-c(M+1)}/[c(M+1)(1-e^{-c})]$.
* On the grid with four subdivisions, $E_1(cm)=\int_{4m}^{\infty}e^{-cu/4}\,du/u$. The integrand is positive and decreasing. Upper and lower endpoint sums on integer grid intervals give enclosures. Beyond $R=8M$ the upper error is $e^{-cR/4}/(cR/4)$.
* Powers of $e^{-c/4}$ are enclosed by integer fixed-point arithmetic with scale $10^{24}$, rounding outwards after each product and division. Machin's identity with the alternating arctangent series encloses $\pi$. Integer square roots enclose $\sqrt N$, and the seventh and eighth exponential Taylor partial sums enclose the initial exponential. The base newform uses the same method with its conductor and one subdivision. With $q=e^{-2\pi/\sqrt{N_0}}$, its Fourier series tail after $M_0=200$ is bounded by $2(M_0+1)q^{M_0+1}/(1-q)^2$.

The resulting rational endpoints, including the entire tail, are
$$
 \frac{31363805640836868946810091}{10^{24}}
 \ \le\ L'(E,1)\ \le\
 \frac{33377934116609983141081226}{10^{24}} .
$$
In particular $31<L'(E,1)<34$ and $L(E,1)=0$ by the sign. Modularity and Gross–Zagier–Kolyvagin give algebraic rank one. The group $E(\mathbf Q)/2E(\mathbf Q)$ has order 8 because $E$ has full rational two-torsion. Its injection into the independently verified order-8 Selmer group is therefore surjective. The specified covering has a rational point, and clearing denominators yields a point on the original integer quartic with $D\ne0$. [The analytic-rank-one theorem](https://math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=50)

Run the following command from this directory to reproduce the interval and the local covering check using only the Python standard library.

```sh
python -B analytic1187.py
```

## Explicit point from relative descent

The primitive integer point, in the order $A,B,C,D$, is
```
14181243078833089615711114174562682561031
1714081485182340418892513728638875547351
34427344541927628193480931294220350520482
846258433228003925543317570387363468033
```

For reference, the auxiliary two-isogenous curve is $y^2=x(x^2+32nx+(18n)^2)$. One of its two-covers has equation $v^2=-3536t^4+1316t^3+1858t^2+21492t-3645$. A relative descent gave the primitive vector $(112697,-52758,-90870,-55887)$ on a pair of quadrics and then the following point on that two-cover:
$$
 (t,v)=\left(\frac{1072544903}{802153412},\frac{11447646808990631189}{80431262047905218}\right).
$$
The [PARI/GP 2.17.3 reconstruction](map1187.gp) checks the quartic equation, the point on the auxiliary elliptic curve, its dual-isogeny image, and the original integer equality. The final coordinates and their H3 hypotheses also have a [Lean kernel certificate](ExplicitPoints.lean). Direct verification of the four integers suffices for the existence claim at $n=1187$.
