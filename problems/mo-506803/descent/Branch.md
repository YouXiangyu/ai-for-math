# A norm obstruction for quadratic changes that split the Gaussian conditions

Let $k=a/b$ be the slope of the two-covering and use the coordinate
$$ t=(k+1)/(k-1). $$
The linear factors $a+b$ and $a-b$ then vanish at $0$ and $\infty$. The quadratic $H=a^2-2ab-b^2$ has roots $1\pm\sqrt2$ in the new coordinate as well. The roots of $K$ are $1\pm\sqrt{-2}$, and those of $G$ are $(-1\pm\sqrt{-2})/3$.

Consider a quadratic extension of the parameter line given by $s^2=D(t)$ where $D$ is a rational polynomial of degree at most two, viewed as a homogeneous quadratic at infinity. Assume that its values at $0,\infty$ and at $1+\sqrt2$ are each minus a nonzero square in the corresponding residue field. This is the specific way of making the Gaussian conditions split considered here. It excludes a branch point at those places. No hypothesis about varying the coefficients with $n$ is needed.

**Proposition.** Under these conditions, neither the $K$ nor the $G$ splitting requirement becomes automatic by making its required element a square in the respective quadratic extension of the residue field. In each case the evaluation of $D$ is nonzero and its rational norm cannot even be twice a rational square.

## Calculation

Write
$$
 D(t)=-x^2t^2+Bt-y^2,\qquad
 -D(1+\sqrt2)=(u+v\sqrt2)^2 .
$$
Comparing coefficients gives
$$
 3x^2-B+y^2=u^2+2v^2,\qquad 2x^2-B=2uv.
$$
Hence $x^2+y^2=(u-v)^2+v^2$. At $\delta=\sqrt{-2}$ one has
$$
 D(1-\delta)=(x^2+B-y^2)+(2x^2-B)\delta.
$$
If its norm were $2m^2$, the equations would imply
$$
 2m^2=(4x^2-u^2-2v^2)^2+2(2uv)^2.                    \tag{1}
$$
Clear denominators by scaling $x,y,u,v$ by a common integer and $m$ by its square. Unless all four variables vanish, divide out any common power of 2. Equivalently apply the following descent. Put $j=4x^2-u^2-2v^2$. In (1) the last term is divisible by 8. Thus $j$ is even, and $m$ must be even by reduction modulo 4. It follows that $j^2$ is divisible by 8 and $4\mid j$. So $u^2+2v^2\equiv0\bmod4$, forcing $u,v$ even. The conic equation now forces $x,y$ even. Equation (1) gives $8\mid m^2$ and therefore $4\mid m$. Divide the four coordinates by 2 and $m$ by 4, obtaining the identical system. Infinite descent proves $x=y=u=v=0$, and the linear equation gives $B=0$. This is impossible for the specified $D$.

The involution $t\mapsto-1/t$ exchanges the two linear places and permutes the $H$ roots. Applying the argument to $t^2D(-1/t)$ gives the same obstruction at the $G$ roots, because $-1/(1-\delta)=(-1-\delta)/3$ and multiplication by a square preserves the indicated norm class.

At a $K$ root the required class is $n\delta$ up to conjugation and squares, using $\delta=(a-b)/b$. At a $G$ root use $\delta=(a+b)/a$. This element cannot already be square in $\mathbb Q(\delta)$ since its norm is $2n^2$. It becomes square after adjoining a square root of the evaluated $D$ only if that evaluation is in the same square class, whose norm is twice a square. The contradiction above rules this out for either root field.

[Branch.lean](Branch.lean) proves the rational coefficient obstruction, including the descent and clearing of denominators, as `NakaoBranch.branch_obstruction`. The translation to root fields and the involution are written arguments. The [different mod-64 obstruction](Dyadic.md) concerns a subsequent quadratic change on a particular family. Neither statement excludes arbitrary arithmetic choices of the slope, nor does either furnish a counterexample to the original conjecture.
