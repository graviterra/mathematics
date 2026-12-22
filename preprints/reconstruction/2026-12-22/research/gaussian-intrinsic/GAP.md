# One finite witness decides generation of a constant scalar

**Graviterra · Gaussian flags and reconstruction · Written proof**

For a scalar $c\in\mathbb Q_2$ acting in the original arithmetic geometry, write $G_c$ for its graph. Let $B$ be the [common coefficient field](DEPTH.md). We prove an exact distance dichotomy
$$
          \boxed{\quad \min_{P\in D_2}\rho(P,G_c)=
                          \begin{cases}0 & c\in B,\\1 & c\notin B.\end{cases}\quad} \tag{1}
$$
The distance permits **all** binary relations, even ones with kernels or restricted domains. The same formula holds on any fixed regular shape. Consequently
$$
   c\in B
      \quad\Longleftrightarrow\quad
   \text{some finite rational construction }P\text{ satisfies }
                2\,r(P\cap G_c)>r(P).                            \tag{2}
$$
One can use rational weighted cuts with rational thresholds. This is an exact existence criterion in limiting ranks. It gives no finite-depth stopping rule. For affine coordinates that are constant in the arithmetic model, the exclusion side of (1) does not require a search over sequences of approximations.

## 1. No intermediate scalar ideal is generated at a fixed shape

First fix any $a,b>0$ in [the polynomial model](COEFFICIENTS.md#1-the-test-at-a-fixed-shape). Write $V_N$ for the finite free module at this shape. We show that a sequence $2^{t_N}V_N$, with $0\le t_N\le N$, can represent a generated subspace only if its limiting rank is zero or one.

Use dyadic sizes $L_N=2^{\lceil\log_2 N^2\rceil}$. The original degree sequences $p_N,q_N$ have positive limiting ratios to $L_N$ along the chosen ultrafilter. Replace them by $\lfloor \gamma L_N\rfloor,\lfloor\eta L_N\rfloor$ using those limiting ratios. Renormalize the weights by $1/L_N$ and compensate in the thresholds by the corresponding positive constant. For finite terms and for the added ideal these replacements cost zero limiting distance. For the inputs use [the nearby-shape estimate](CHAMBER.md#2-matching-nearby-shapes). The split injections there also take the ideal into the same ideal with only the missing dimension charged.

Use these same rounded degrees at dyadic $L$ and variable ring depth $n$, giving modules $V_{n,L}$ of free ranks $d_L$. For a fixed finite term $P$ write $P_{n,L}$ for the corresponding submodule. The [dyadic argument](DEPTH.md#1-dyadic-degrees-and-ordinary-limits) applies to these shapes too. In detail, doubling the degrees of the source by the eight-copy substitution lands in bidegree $(2p+2n+2,2q+1)$, and the rounded target degrees at $2L$ are $2p$ or $2p+1$, and $2q$ or $2q+1$. The latter space embeds by a monomial into the same target. The loss from missing dimension and weight strips is $O_{\gamma,\eta,P}(n/L)$ for large $L/n$. Summation over dyadic sizes and then the kernel monotonicity at fixed size show the ordinary limit exists whenever $n\to\infty$, $L/n\to\infty$ through dyadic sizes $L$. This applies to each kernel of the fixed equations on the free coordinate domains, and to their projected readouts.

There is a stronger implication for reductions of submodules. Put $n=\lfloor N/2\rfloor$, $L=L_N$, and use the very same matrix of equations at the three depths $N,n,N-n$. Denote its kernel on the selected free input domains by $K_{j,L}$ at depth $j$. Its reduction to depth $n$ lies in $K_{n,L}$, and
$$
    \ell(\operatorname{red}_n K_{N,L})=\ell(K_{N,L})-\ell(K_{N-n,L}).
$$
Here $\ell$ is unnormalized binary length. The kernel of reduction is exactly the image of $K_{N-n,L}$ under multiplication by $2^n$. Since the three normalized kernel ranks have the same limit, the difference between $K_{n,L}$ and the reduced kernel has length $o(n d_L)$. Projecting the solutions can only decrease that difference. Hence
$$
          \frac{\ell(\operatorname{red}_n P_{N,L})}{n d_L}
                -\frac{\ell(P_{N,L})}{N d_L}\ \longrightarrow\ 0 .   \tag{3}
$$
This applies to all finite terms, by recording every witness with a separate variable and clearing the rational matrices once for all depths. Reduction on submodules contracts unnormalized symmetric distance by mapping sums onto sums and intersections into intersections. Thus its normalized Lipschitz constant is at most $N/n$. Approximation passes (3) to every generated label in these local coordinates.

For $2^{t_N}V_{N,L}$ put $\theta=\lim_{\mathcal U}t_N/N$. The original rank is $1-\theta$ and the reduced normalized rank is $\max(0,1-2\theta)$. They agree only at $\theta=0$ or $1$. This proves the assertion.

## 2. Old invariant relations are ordinary coefficient subspaces

At a fixed regular shape let $A$ be the ring of all maps with generated graph. Call an old relation invariant if every member of $A$ carries it into itself on tuples. These are the only invariances added to the requirement that it be generated.

In arity one, the [invariant-subspace argument](CHAMBER.md#1-an-invariant-hull-recovers-the-extreme-coordinates) gives precisely a uniform ideal $2^{t_N}V_N$ in the arithmetic coordinates. We record why the proof applies to a single fixed regular type. Use its polynomial lattice and the [bounded comparison to the pattern lattice](CHAMBER.md#2-matching-nearby-shapes). Every local generated relation is preserved by the same low-degree tests of [the pattern argument](WEIGHTS.md), by the fixed-shape strip bound. Every fixed grid projection on the three pattern coordinates is still generated by the local plane-radius argument of [Section 1 of the transfer theorem](COEFFICIENTS.md#1-the-test-at-a-fixed-shape). The pattern coordinates now have bounded normalized ranges. The fraction with angular length below $\delta M$ tends to zero as $\delta\downarrow0$ by counting patterns, and both normalized outer gaps are bounded above and away from zero. Thus the box interpolation, leakage on uniform ideals, two-direction transfers and final rectangular averaging of the invariant-subspace argument apply without the chamber truncation or the sum over types. The identical conclusion for the graph proof gives a single arithmetic scalar for any invariant total graph. In particular Section 1 shows that the only invariant unary labels are zero and the whole space.

Now let $P$ be an invariant generated relation of arity $m$. Every coordinate projection, its kernel in the other coordinates, and every rational projection of $P$ is invariant. Choose a subset of coordinates of maximal size $s$ onto which $P$ projects fully. The kernel must be zero. Otherwise some remaining coordinate of the kernel is nonzero, hence full by unary invariance, contradicting maximality. Thus $P$ is a graph on $V^s$. Each entry of its operator matrix is a generated total graph invariant under $A$, by restriction to an axis followed by projection. It is a scalar of $B$ by the local graph result and the [fixed-shape theorem](COEFFICIENTS.md). Conversely every such coefficient graph is invariant. Therefore the invariant generated relations are exactly
$$
                      [S]=S\otimes_B V,\quad S\le B^m.
$$
Here the bracket means the image of a coefficient matrix for the given subspace on copies of $V$. We also use the bracket for subspaces over $\mathbb Q_2$ in the ambient geometry. Ordinary elimination shows that their ranks are their coefficient dimensions and their lattice operations are the ordinary ones after extending scalars.

## 3. The minimizing relation can be taken invariant

Fix finitely many ordinary $\mathbb Q_2$-subspaces $W_j\le\mathbb Q_2^m$, nonnegative weights $b_j$ and a real number $u$. On the closed lattice of generated $m$-ary relations minimize
$$
                  F(P)=u\,r(P)-\sum_j b_j\,r(P\cap[W_j]).
$$
This function is bounded and continuous. It is submodular, since rank is modular and $(P\cap[W_j])+(Q\cap[W_j])$ is contained in $(P+Q)\cap[W_j]$.

There is a largest minimizer. Indeed if $h$ is the infimum, take $P_i$ within $2^{-i}$ of $h$. Every finite sum starting at index $i$ is within $2^{1-i}$ of $h$ by submodularity. Increasing limits give the same bound on the tail joins. Their decreasing limit is a minimizer. Finite sums of minimizers are minimizers, and taking a sequence of such sums approaching the supremal rank yields the largest one by continuity and strictness.

Every unit of $A$ fixes the coefficient targets and acts on the old lattice isometrically, so fixes the largest minimizer. Every $T\in A$ is a sum of two units by [the rank Fitting decomposition](DIVISIBILITY.md#1-a-complete-algebra-of-operators). On its invertible summand write $T=2T-T$. On the complementary summand write $T=I+(T-I)$, with the latter difference invertible by a convergent geometric series. Combine the two decompositions on the summands. Thus the largest minimizer is invariant under all $A$. Section 2 now proves
$$
  \boxed{\displaystyle
     \min_P F(P)=\min_{S\le B^m}
           \left(u\,\dim S-\sum_j b_j\dim(S_{\mathbb Q_2}\cap W_j)\right).
        }                                                        \tag{4}
$$
In particular a line of irrational slope over $B$ lies in no $B$-line after extension of scalars. With $u=1,b_1=2$ for this line the right side is zero, giving (1) locally after adding its rank one.

For the global statement, a finite term restricts to a local term at almost every chamber point. Integrate the local lower bound by [the local distance calculation](CHAMBER.md#4-the-scalar-membership-test-is-local), then pass to the completion. The same works for every objective (4), since the targets have fixed arithmetic coefficients and the comparison of nearby shapes holds with those graphs. Constant coefficient subspaces over $B$ attain the optimum globally. Zero is an approximant at distance one for every scalar graph. Conversely any generated graph is approximated to distance less than one by a rational finite term. This proves (1) and (2).

## 4. A transcendental arithmetic scalar has exactly the shear's rank law

Write $d=[B(c):B]$, allowing infinity. For any $n\le d$ let $W_n(c)\subseteq(\mathbb Q_2^l)^n$ be the $l$-dimensional subspace of lists
$$
                   (v,cv,\ldots,c^{n-1}v).
$$
For every $S\le(B^l)^n$,
$$
           n\dim(S_{\mathbb Q_2}\cap W_n(c))\le\dim S.
$$
Indeed project each block onto the same $s$ coordinates on which the first block of the intersection of dimension $s$ projects fully. The projected $B$-space after extension contains all lists of the displayed form on those $s$ coordinates. No nonzero $B$-linear functional vanishes on these lists by independence of the first $n$ powers. Hence the projection has dimension $ns$. Equation (4) gives the corresponding inequality
$$
                   n\,r(P\cap[W_n(c)])\le r(P)                     \tag{5}
$$
for **every** generated relation $P$.

Take an old domain $Y\le V^l$ and a pencil $A-tJ$ of old coefficient matrices with $b$ output coordinates over $B$. Put $K_c=Y\cap\ker(A-cJ)$. In $Y^n$ form the old relation
$$
                 R_n=\{(y_0,\ldots,y_{n-1}):
                     A y_i=J y_{i+1}\ (0\le i<n-1)\}.
$$
Its intersection with $[W_n(c)]$ has rank exactly $r(K_c)$, since the old domain is fixed by the arithmetic scalars. Let $s$ be the generic image rank of the pencil on $Y$ under rational specialization. For distinct rationals $q_j$, $1\le j\le n$, use the invertible change of variables $y_i=\sum_j q_j^i z_j$. The equations become the first $n-1$ Vandermonde rows applied to the list $(A-q_j J)z_j$. The last missing row can cost at most $b$ in image rank. Taking all the individual ranks arbitrarily close to $s$ by [interpolation](SPECIALIZATION.md#2-the-interpolation-bound) gives
$$
            n\,r(K_c)\le r(R_n)\le n(r(Y)-s)+b .                 \tag{6}
$$
For $d=\infty$ this bounds the kernel rank by its generic value. The reverse inequality follows from the same specialization bound over the arithmetic field $\mathbb Q_2$. Thus every pencil at $c$ has generic rank. The [two-pencil reduction](SPECIALIZATION.md#3-every-finite-construction-reduces-to-two-pencils) proves that **every finite test in $c$ and old parameters gives the same answer as at the original shear**. No conjugator for an arithmetic scalar is being asserted. Indeed arithmetic scalars are central in the full arithmetic table and cannot be moved by inner conjugation there.

If $d$ is finite, the image of the minimal polynomial over $B$ distinguishes $c$ from the generic rank law. Its coefficients are available through their old graphs, since they are in $B$. They can also be replaced by sufficiently close finite terms to retain a strict discrepancy. This gives an exact criterion for the one-operator law.

**Exact operator distance.** Take the list relation $P=\{(v,Tv,\ldots,T^{n-1}v)\}$ for an old total map $T$. Its rank is one, so (5) bounds agreement with $c$ by $1/n$, since $T$ commutes with $c$. For finite $d$ take $n=d$ and use the [companion matrix on $d$ equivalent summands](DIVISIBILITY.md#6-two-consequences-for-scalar-questions) with the coefficients of the minimal polynomial in $B$. For infinite degree let $n$ increase. Thus in the seven-reading diagram
$$
               \boxed{\ \min_{T\in A(D)}\operatorname{rk}(cI-T)
                            =1-\frac1{[B(c):B]}.\ }              \tag{7}
$$
Use $1/\infty=0$. A nearest total graph has twice this distance in graph rank. These results are written proofs.
