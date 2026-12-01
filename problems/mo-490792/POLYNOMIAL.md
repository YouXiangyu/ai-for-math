# 相关二元多项式的不可约性

在 MathOverflow 490792 的讨论中，Will Sawin 建议固定指标的剩余类，再考察多项式分解和同余障碍。对于 $n=ak+b$，有 $n^6+6^n=P_{a,b}(k,6^k)$，其中

$$
P_{a,b}(X,Y)=(aX+b)^6+6^bY^a.
$$

当 $a,b$ 为自然数、$a>0$ 且 $\gcd(b,6)=1$ 时，$P_{a,b}$ 在 $\mathbb Q[X,Y]$ 中不可约，而且没有素数能整除它在所有整数点的取值。两个结论同时适用于原题的剩余类 $(a,b)=(42,7),(42,35)$。[MathOverflow 原讨论](https://mathoverflow.net/questions/490792/is-n66n-composite-for-all-n1)

## 证明

先证明 $X^6+6^b$ 在 $\mathbb Q[X]$ 中不可约。取其任一不可约因子 $g$，设 $d=\deg g$，并在 $K=\mathbb Q[X]/(g)$ 中取 $X$ 的像 $u$。因为 $u^6=-6^b$，对这个等式取域范数得到

$$
N_{K/\mathbb Q}(u)^6=(-6^b)^d.
$$

两边的 $2$ 进赋值满足 $6v_2(N(u))=bd$。因为 $\gcd(b,6)=1$，有 $6\mid d$。又因 $1\le d\le6$，必有 $d=6$。

现在考虑 $\mathbb Q[Y][X]$ 中关于 $X$ 首一的多项式 $X^6+6^bY^a$。如果有非平凡分解，因子的 $X$ 首项系数之积为 $1$，可以将二者都归一成首一且正次数的多项式。代入 $Y=1$ 会保留这两个次数，这与刚证明的不可约性矛盾。最后，$X\mapsto aX+b$ 是 $\mathbb Q[Y][X]$ 的自同构，因此也保留不可约性。

若某个素数整除所有整数点上的取值，则它特别整除 $P(0,0)=b^6$ 与 $P(0,1)=b^6+6^b$。这两个数互素，故这样的素数不存在。Lean 直接在自然数点上证出这一结论，两个见证也都属于整数点。

这些定理处理了原讨论提出的两类障碍。特殊化 $Y=6^k$ 后是否存在素数值仍然开放。域范数论证沿用 Mathlib 中关于 `X_pow_sub_C_irreducible_of_prime` 的证明思路，这里用 $2$ 进赋值处理合数次数 $6$。未核定这一应用的首创性。[固定版本的 Mathlib 源码](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/KummerPolynomial.lean)

## 复算

在使用 Lean `4.33.1` 和 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` 的已构建项目中执行

```powershell
lake env lean 'D:\path\to\mo-490792\Polynomial.lean'
```

`affine_irreducible` 证明上述二元多项式不可约，`no_fixed_prime` 证明没有固定素因子。两个定理的公理列表与退出码见 [polynomial-verification.txt](polynomial-verification.txt)。
