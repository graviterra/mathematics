# Four subspaces and the cost of a rational obstruction

[Application to Zakharov's conjecture](README.md) · [Two-dimensional target](pencil.md)

The following result applies to an arbitrary number of free coordinates. Only the number of simultaneous upper rank conditions is restricted. The lower rank tests can be as numerous as desired.

## Theorem

Let $T$ be a finite dimensional rational vector space, $K=\overline{\mathbb Q}$ and $Y:T\to K^e$ a $\mathbb Q$-linear map. Write $T_K=T\otimes_{\mathbb Q}K$. Fix at most four rational subspaces $H_i\le T$ and set $a_i=\dim_K\langle Y(H_i)\rangle_K$. Prescribe finitely many polynomial nonvanishings over $\mathbb Q$ on the matrix of the map, all true at $Y$.

Seek $f:T\to\mathbb Q^e$ satisfying the nonvanishings and

$$
\dim_{\mathbb Q} f(H_i)\le a_i.
$$

With at most three subspaces this always succeeds. With four, **failure implies** the following conditions for some single integer $g\ge 2$. For every partition into two pairs, put

$$
C=(H_i+H_j)\cap(H_k+H_l),\qquad U_s=C\cap H_s.
$$

Then for all four indices $s$,

$$
g\le \dim U_s\le \dim C-g. \tag{1}
$$

In particular **one cut of dimension at most three suffices for descent**, in any target dimension. These necessary conditions can be strengthened to a polynomial test over $\mathbb Q$. Form the matrix of

$$
M(z):\bigoplus_{s=1}^4 H_s\longrightarrow T\oplus T,\qquad
(h_s)\longmapsto(h_1+h_3+h_4,\ h_2+h_3+zh_4). \tag{2}
$$

Failure requires that the gcd of its nonzero minors of generic maximal size have an irreducible factor of degree $g\ge2$. The parameter giving this factor belongs to a summand of the four **image** subspaces. In particular the test uses the **source** alone to certify success when the gcd splits into linear factors. The gcd for generic rank zero is 1.

## Proof

### Step 1. Separate the target into summands

Let $A_i=\langle Y(H_i)\rangle_K$. It is enough to find a rational map satisfying the open conditions with $f(H_i)$ in rational subspaces of dimensions $a_i$. Those subspaces may move.

We use the finite-dimensional four-subspace classification of Gel'fand and Ponomarev over an algebraically closed field, in the form of [Herrmann, Theorem 14, p. 113](https://www.math.uh.edu/~hjm/1973_Lattice/p00105-p00118.pdf#page=9). Decompose $(K^e;A_1,A_2,A_3,A_4)$ as a direct sum of indecomposable systems. The only summands needing nonrational coefficients have the following form on $K^n\oplus K^n$,

$$
K^n\oplus0,\quad 0\oplus K^n,\quad
\{(v,v)\},\quad \{(v,J_n(t)v)\}, \tag{3}
$$

where $J_n(t)$ is a single Jordan block and $t\notin\mathbb Q$. Indeed all other discrete forms in the classification use rational matrices. Duality of (3) followed by the identification $(a,b)\mapsto(b,-a)$ gives the transpose block, which is similar. Reordering the four pairwise complementary spaces again gives (3) in the desired order. For clarity, swapping the axes replaces the operator $J$ by $J^{-1}$, interchanging positions two and three by $(x,y)\mapsto(x-y,-y)$ replaces it by $J(J-I)^{-1}$, and interchanging positions three and four by $(x,y)\mapsto(x,J^{-1}y)$ replaces it by $J^{-1}$. These transformations preserve a single Jordan block up to similarity since their scalar derivatives at $t$ are nonzero. They preserve the degree of the parameter over $\mathbb Q$. With fewer than four subspaces, pad with zero spaces. A summand of form (3) is then impossible.

Once the axes, diagonal and graph have been chosen, two or more Jordan blocks in the graph operator would split the four-subspace system, so indecomposability gives a single block. See also [Enomoto and Watatani, §9(A)(4)](https://arxiv.org/pdf/math/0404545#page=23) for the complex version.

Choose one basis giving this decomposition. Work on the components of the transformed map separately. In a rational summand the constraints are linear over $\mathbb Q$, with no condition on the component except that it take each $H_i$ into its assigned subspace. In (3) we allow $t$ to vary. We claim that unless (2) loses rank at $t$, the component maps are parametrized by rational functions over $\mathbb Q$ defined at the given solution, including $t$ as a parameter.

### Step 2. Reduce a Jordan block to a scalar

For $n=1$ write the map as $(p,q)$ in two rows. Membership of the four images amounts to the functional $(q,-p)$ killing the image of (2). If $M(t)$ has generic rank, an invertible minor of that size gives a rational parametrization by Gaussian elimination, defined at $t$.

For general $n$, identify $K^n$ with $K[\epsilon]/(\epsilon^n)$ so that the block acts by multiplication by $t+\epsilon$. The identical equations on two rows now use $M(t+\epsilon)$ over this ring. The same pivot is a unit since its constant term is nonzero. All larger minors vanish identically in $z$, so eliminating the pivot leaves a zero residual matrix, also over the truncated polynomial ring. With $z$ variable, inversion of the pivot at $z+\epsilon$ uses rational functions of $z$ defined at $t$. The free variables have $n$ scalar coefficients each. This proves the claim for every block, including the original map at the original parameter.

If every nonrational summand admits this parametrization, use their independent parameters, the free variables from the rational summands and a variable final matrix $G\in\operatorname{GL}_e$. At the original values and with $G$ undoing the basis change, their composite is $Y$. The product of the specified nonvanishings, the pivot denominators and $\det G$ therefore gives a nonzero polynomial after clearing denominators. A nonzero polynomial over an infinite field does not vanish on its entire affine space, by induction on the number of variables. Specialize all parameters to rationals. Each new image fits its assigned dimension, and all required nonvanishings hold.

Consequently failure forces a rank loss of (2) at one of the nonrational parameters $t$. Its minimal polynomial of degree $g=[\mathbb Q(t):\mathbb Q]$ divides every maximal minor of generic size. This proves the polynomial assertion.

### Step 3. Restrict to any cut

First take the cut $12\mid34$. In the kernel of (2) both $h_3+h_4$ and $h_3+zh_4$ belong to $H_1+H_2$. For $z\ne1$ this puts $h_3,h_4$ there separately. Both $h_1$ and $h_2$ lie in $H_3+H_4$. Thus every kernel vector belongs to $\bigoplus U_s$ after extension of scalars. The converse for kernel vectors of the restricted matrix is immediate. This holds both generically and at $t$. So the restricted matrix, with target $C\oplus C$, still loses rank at $t$.

Quotient the second copy of $C$ by $U_2$ and remove the columns of $U_2$, which contribute constant rank $\dim U_2$. The only entries involving $z$ are now in columns from $U_4$ and rows from $C/U_2$. Every minor has degree at most

$$
\min(\dim U_4,\ \dim C-\dim U_2).
$$

Some generically nonzero minor vanishes at $t$, so this minimum is at least $g$. For any reordering the same kernel dimension jump holds at the transformed cross-ratio. Indeed the four coefficient columns in (2) are the four projective points $(1,0),(0,1),(1,1),(1,z)$ tensored with the respective subspaces. A projective change acts by invertible row operations and nonzero rescalings on column groups, both generically and at the specified parameter. The cross-ratio transforms by an invertible rational fractional linear map and still has degree $g$. Within a fixed cut one can put any index in position four and, separately, any index in position two. This proves (1) for every cut. $\square$

## Sharpness for the linear problem

The [quadratic example](pencil.md#an-exact-quadratic-example) has $\dim T=4$, every $H_i$ of dimension two and every cut equal to $T$. Its original map has rank two, but every rational map satisfying the four upper bounds has rank at most one. Thus the cut threshold three cannot be increased in the general linear statement. This example supplies no extremal configuration for Zakharov's problem.
