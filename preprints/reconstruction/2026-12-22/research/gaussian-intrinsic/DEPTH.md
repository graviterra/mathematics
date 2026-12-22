# Depth compatibility forces ordinary 2-adic scalars

**Graviterra · Gaussian flags and reconstruction · Written proof**

Use the [common coefficient ring theorem](COEFFICIENTS.md) and the [full ambient graph theorem](ARITHMETIC.md) for the seven readings. Let $B$ denote the constant arithmetic scalars whose graphs are generated. Write $D$ for the completed generated diagram and $(X,\mu)$ for its ordered chamber. The earlier description embeds $B$ into a quotient of an ultrapower of $\mathbb Q_2$. We show that the ordinary constant field already contains it.

**Theorem.** The ring $B$ is a countable subfield of $\mathbb Q_2$, independent of the ultrafilter, with
$$
               \boxed{ C(D)=L^0(X,\mu;B). }                       \tag{1}
$$
Here an element of $B$ literally acts by its ordinary $2$-adic value in the arithmetic model. The metric on $B$ is discrete. In particular the generated center has no nonzero nilpotents. A unital field embeds into it exactly if it embeds into $B$. Each element of $B$ has polynomial-time computable $2$-adic digits.

The proof uses all consecutive arithmetic depths. The key auxiliary observation is that a scalar graph can be recognized by comparing two copies of the same relation on the two factors of a tensor square. This test uses no proposed scalar as a parameter. It allows the scalar to be recovered at every large depth even if one started with a single ultrafilter.

## 1. Dyadic degrees and ordinary limits

Write $R_N=\mathbb Z/2^N$ and put
$$
 V_{N,L}=\big(R_N[X_1,X_2,X_3,Y_1,Y_2,Y_3]/(\textstyle\sum X_iY_i)\big)_{L,L},
                  \qquad \operatorname{rank}_{R_N}V_{N,L}=(L+1)^3 .
$$
Use centered scores in a lifted frame with weights $w_i/L$ on $X_i$ and $-w_i/L$ on $Y_i$, where $\sum w_i=0$. We use rational weights and thresholds, hence a countable dense list of terms. Take fixed lifts over $\mathbb Z_2$, for instance integral binary matrices of odd determinant and their inverse transposes. All weighted inputs are spanned by the designated monomials in a normal basis in their frame. In particular at **fixed $L$** these are reductions of free coordinate summands at every depth. We use fixed integral matrix operations after clearing rational denominators, as allowed in the rank limit.

We consider also $V_{N,L}^{\otimes 2}$ over $R_N$. Each input there is a cut on one factor tensored with the entire second factor, or vice versa. Normalize length in each setting by $N$ times its own ambient free rank. In either setting let $f_{N,L}(P)$ be the rank of a fixed finite term. Distances of two terms are included using sums and intersections.

For $L\ge 4N$ the [degree-doubling calculation](COEFFICIENTS.md) gives
$$
                 |f_{N,2L}(P)-f_{N,L}(P)|\le C_P\,N/L .          \tag{2}
$$
We give the details needed for the two changes here, namely allowing a fixed finite depth and also a tensor square. In the localization inverting $X_1$ take
$$
 X_i\mapsto X_i^2,\qquad Y_2,Y_3\mapsto Y_2^2,Y_3^2,\qquad
 Y_1\mapsto Y_1^2-\frac{\sum_i X_i^2Y_i^2}{X_1^2}.
$$
This respects the incidence relation. The correction has an even numerator. After multiplication by $X_1^{2N}$ all surviving terms have no denominators, since terms with $N$ corrections vanish. The map from the original ring to its localization is injective by the free normal basis and the domain property modulo two. Use the eight further multipliers
$$
      X_1^{2-a-b}X_2^a X_3^b Y_2^cY_3^{1-c},
                         \qquad a,b,c\in\{0,1\}.
$$
This gives a split injection from eight copies of $V_{N,L}$ into bidegree $(2L+2N+2,2L+1)$. Modulo two, on the chart $X_1=Y_3=1$, the three free variables $X_2,X_3,Y_2$ show the eight images have different exponent parities over the squares. A bihomogeneous element vanishing on this chart as a polynomial is zero by inverting those two coordinates before dehomogenizing. The injection modulo two therefore gives a unit minor. The single copy of $V_{N,2L}$ injects into the same target by an ordinary monomial multiplier of bidegree $(2N+2,1)$.

Both missing fractions are $O(N/L)$ by the dimension formula. In each adapted basis the substitution on any variable differs from its square by twice a polynomial of bounded bidegrees divided at worst by $X_1^2$. At most $N-1$ such error factors survive. Thus with target normalization $1/(2L)$ every input weight moves by $O_w(N/L)$, including the clearing factors and multipliers. For a nonconstant score each such strip has mass $O_w(N/L)$ by the fixed-shape weight estimate in [the chamber comparison](CHAMBER.md#2-matching-nearby-shapes). A constant test is exact on the image. The estimate on both a cut and its opposite gives rank distance $O_w(N/L)$ after the injections. Taking the tensor squares of the injections changes the codimension fraction by at most a factor two. The two-leg inputs have the same error bound by the direct copy identity. All operations commute with identical copies. An injection commutes with sums, intersections and images, and for a preimage its extra error is bounded by the domain arity times the missing fraction, by projecting to missing coordinates. Nonexpansion now proves (2).

An additional relation allowed in (2), in either setting, is any **primitive scalar line** at depth $N$,
$$
               G_\ell=\{(a z,b z):z\text{ arbitrary}\},
                \qquad \ell=[a:b]\in\mathbb P^1(R_N).
$$
At least one of $a,b$ is a unit. The coefficients can depend arbitrarily on $N$ but are the same at the two compared degrees. The injection commutes with the line, so only the missing fraction is charged. The constant in (2) is uniform in that line.

For each $N$ the limit $f_N(P)=\lim_{k\to\infty} f_{N,2^k}(P)$ exists by summing (2), with error at degree $L=2^k$ bounded by $2C_P N/L$. Now take a term **without** extra lines. We claim that
$$
                        f_\infty(P)=\lim_{N\to\infty} f_N(P)      \tag{3}
$$
exists as an ordinary limit. Express the term as the image of the solutions to a finite system of homogeneous integral linear equations, with a product of input predicates and unrestricted variables as domain. Use separate witnesses for each sum or image and equality of witnesses for the intersections and preimages. With $A$ the equations and $F$ the output coordinates, the rank is the rank of $\ker A$ minus that of $\ker(A,F)$. These kernel ranks are themselves finite terms with the given product restrictions, so both have the dyadic limits. For fixed $L$, on the indicated free coordinate domains the equation matrices are reductions of fixed $\mathbb Z_2$ matrices. Each normalized kernel length is nonincreasing in $N$, since an elementary divisor of valuation $v$ contributes $\min(N,v)/N$ before division by the ambient free rank. This remains true after the dyadic degree limit. Both limits in $N$ therefore exist separately, proving (3). No monotonicity of a projected relation is required.

In particular, for
$$
                       L_N=2^{\lceil\log_2(N^2)\rceil}
$$
all finite test ranks converge ordinarily to (3), in both settings. The same holds for distances, first-projection defects and vertical kernels. Since $L_N/N^2$ stays in $[1,2]$, on every free ultrafilter this model is a single regular shape, with all scores renormalized by a common positive factor in the limit. Varying that factor by a quantity tending to zero costs vanishing rank by the strip bound. Hence the shape theorem applies to it.

## 2. Testing a scalar without naming it

Let $\alpha\in B$ for the original ultrafilter. By the common coefficient ring theorem and Section 1, on $V_{N,L_N}$ choose finite terms $P_j$ whose limiting graph distances to $\alpha$ are at most $2^{-j}$. In particular their pairwise limiting distances are at most $2^{-i}+2^{-j}$. Their first-projection and vertical defects tend to zero as $j\to\infty$.

For the tensor square, write $P_j^{(1)},P_j^{(2)}$ for the same calculation performed on the inputs of the first or second factor. Equivalently at each stage take the relation tensored with a free copy of the other factor. This identity holds for all operations since in a basis of the unused factor it is the direct sum identity. The operation is isometric for the normalized distances. A scalar graph represented by a line gives the **same** tensor-square relation on either factor. The arithmetic prescription for $\alpha$ indeed gives primitive lines up to zero limiting distance. Divide its representing pair $(2^{s_N},b_N)$ by the common power of two, of exponent at most $s_N=o(N)$. This changes the graph rank by at most $s_N/N$. Hence
$$
                \rho_\infty(P_j^{(1)},P_j^{(2)})\le 2^{1-j}.      \tag{4}
$$

Take any other free ultrafilter on $N$. By (3) the limits of the pairwise distances, defects, and (4) are unchanged. The $P_j$ therefore converge there as $j\to\infty$ to a total graph $G_T$, and its two tensor-square copies agree. The copies operation extends to the full ambient graph table by the same stage direct sum identity. In particular $T^{(1)}=T^{(2)}$ in that table. For any ambient graph operator $A$ on one factor, $A^{(1)}$ commutes with $T^{(2)}$. This is ordinary commutation of matrices acting on separate tensor factors after clearing central denominators of exponent $o(N)$ by [the ambient graph lemma](ARITHMETIC.md#2-scalar-sequences-and-arbitrary-graphs). It follows that $A^{(1)}$ commutes with $T^{(1)}$. The first-copy operation is isometric and respects composition, so $A$ commutes with $T$. The ambient center theorem now gives a scalar in that ultrafilter, again represented by primitive lines.

Let $\rho_N$ denote distance at depth $N$ in the infinite dyadic degree limit. For every fixed $j$ we have proved
$$
      \limsup_{N\to\infty}\ \min_{\ell\in\mathbb P^1(R_N)}
                       \rho_N(P_j,G_\ell)\le 2^{-j}.             \tag{5}
$$
Indeed every free ultrafilter admits a choice of lines at distance at most this in its limit. The uniformity in (2) permits replacing $L_N$ by the dyadic limit. Any infinite subsequence contradicting (5) would belong to some free ultrafilter.

Choose lines $\ell_N$ so that for **every fixed** $j$,
$$
            \limsup_{N\to\infty}\rho_N(P_j,G_{\ell_N})\le2^{-j}.  \tag{6}
$$
For example choose increasing depth cutoffs so that beyond cutoff $r$ the minimum for $P_r$ is at most $2^{1-r}$, and for $j\le r$ the distances from $P_r$ to $P_j$ are at most $2^{-j}+2^{1-r}$. These cutoffs exist by (3) and (5). Use a minimizing line for $P_r$ between successive cutoffs and apply the triangle inequality.

## 3. Comparing two depths

For any integral term $P$ at fixed degree $L$, reduction from depth $N+1$ to $N$ takes $P_{N+1,L}$ **into** $P_{N,L}$. The injection in the other direction, given by multiplication by two on any lift, takes $P_{N,L}$ into $P_{N+1,L}$. Both facts follow by transporting witnesses for the defining equations. The coordinate domains have both properties by Section 1.

Let $\ell$ be a primitive line at depth $N+1$ and $\bar\ell$ its reduction. Reduction maps $G_\ell$ onto $G_{\bar\ell}$. In the other direction the image of $G_{\bar\ell}$ under the injection is exactly the intersection of $G_\ell$ with the doubled ambient space, since one coefficient of the pair is a unit. Thus
$$
        \rho_{N,L}(P,G_{\bar\ell})\le
                           \frac{N+1}{N}\rho_{N+1,L}(P,G_\ell).
$$
Indeed the unnormalized length of $G_{\bar\ell}/(G_{\bar\ell}\cap P_{N,L})$ is at most that of the analogous depth-$N+1$ quotient by reduction. For the reverse quotient with $P$ in the numerator, use the injection. This argument does not assume surjectivity on $P$. Letting $L$ grow through powers of two gives the same inequality for $\rho_N$.

Apply this with $\ell=\ell_{N+1}$ in (6) and use the triangle inequality through $P_j$. For every $j$,
$$
          \limsup_N\rho_N(G_{\ell_N},G_{\bar\ell_{N+1}})\le2^{1-j}.
$$
Hence these consecutive distances tend to zero. At a fixed depth the distance between two primitive lines $[a:b]$ and $[a':b']$ is
$$
                 2\left(1-\frac{\min(N,v_2(ab'-ba'))}{N}\right).  \tag{7}
$$
This follows by taking the quotient by the first line using $(x,y)\mapsto ay-bx$ and measuring the image of the second one. In particular consecutive lines agree modulo $2^{N-o(N)}$.

There is a single $\ell_\infty\in\mathbb P^1(\mathbb Z_2)$ whose reduction has distance tending to zero from $\ell_N$. Indeed after finitely many depths the same coordinate of the pairs is a unit. Normalize it to one. For every $\epsilon>0$ the remaining coordinates at all successive depths $k,k+1$ agree modulo $2^{\lfloor(1-\epsilon)k\rfloor}$ once $k$ is large. Thus the limiting coordinate exists and agrees to that precision at each large $k$ itself. Now apply (7). The limiting line cannot be vertical, since the corresponding relation is, by (6), a graph in the rank limit. Write its ordinary scalar as $\alpha_0\in\mathbb Q_2$.

The graph of $\alpha_0$ is the limit of $P_j$ in **every** free ultrafilter by (6). Consequently the original $\alpha$ equals the action of this constant $\alpha_0$ in the ambient scalar ring. Conversely that same scalar is generated in every such ultrafilter by the regular shape theorem. This proves ultrafilter independence and $B\subseteq\mathbb Q_2$. Every nonzero constant is a unit in the ambient scalar ring, so swapping a generated graph gives its generated inverse. Distinct constant scalar graphs have distance two by (7). Separability makes $B$ countable. Equation (1) and the field criterion now follow from [the coefficient ring theorem](COEFFICIENTS.md).

## 4. Recovering the digits from one finite approximation

A stronger restriction follows from a single sufficiently accurate approximant. We work with $\alpha\in B\cap\mathbb Z_2$, which suffices after multiplication by a fixed power of two. Choose one finite term $P$ with rational input data such that at all sufficiently large $N$ and degree $L_N$ its distance from the ordinary scalar graph is less than $1/16$. Such a term exists by (6), (7) and the uniform error estimate (2). We show how to compute the first $n$ bits of $\alpha$ in polynomial time in $n$, given this one fixed term and a fixed depth cutoff.

At one such depth $N$ write $V=V_{N,L_N}$ of free rank $d_0$ and $G=G_\alpha$. With $\ell$ now denoting unnormalized length, we have
$$
        \ell(E)<Nd_0/16,\qquad \ell(V/H)<Nd_0/16,
$$
where $E$ is the image of $P$ under $(x,y)\mapsto y-\alpha x$ and $H=\{x:(x,\alpha x)\in P\}$. These are exactly the two distance defects. Take $N$ divisible by four, $s=N/4$, and form the computable submodule
$$
                      P'=\{z\in V^2:2^s z\in P\}.
$$
The image of $P'$ under the true difference map is contained in $E'=\{z:2^s z\in E\}$. For $n\le N/4$ the reduction of $E'$ modulo $2^n$ needs fewer than $d_0/8$ generators. Indeed in elementary-divisor coordinates a summand $2^t R_N$ of $E$ contributing to this reduction has $t<s+n\le N/2$, so contributes more than $N/2$ to $\ell(E)$. Conversely the space $H'=\{x:2^s x\in H\}$ has image of dimension greater than $3d_0/4$ modulo two, since each missing coordinate costs more than $s$ in $\ell(V/H)$.

For a proposed residue $a\bmod 2^n$ calculate the minimum number of generators of the image of $P'$ under
$$
                  (x,y)\longmapsto y-a x \pmod{2^n}.
$$
For the correct residue this is less than $d_0/8$. A submodule of a sum of $r$ cyclic groups of $2$-power order has at most $r$ generators, by counting its elements killed by two. For a wrong residue agreeing through bit $n-1$, the image contains $2^{n-1}H'$ modulo $2^n$, by using the true graph on $H'$. This needs more than $3d_0/4$ generators by the preceding bound. The two cases are distinguishable by comparison to $d_0/2$.

Starting at one bit, try the two extensions of the previously recovered prefix. With $N$ a multiple of four at least $4n$ and above the fixed cutoff, this recovers all requested bits. The degree is $O(N^2)$ and the matrices have polynomial dimensions in $N$. Adapted basis changes and normal-monomial reductions are computable by polynomial arithmetic in a fixed number of variables up to degree $O(N^2)$ with $N$-bit coefficients. Finite terms, the indicated preimages and the generator counts require only elimination over $R_N$ and its quotients, by pivoting on entries of least valuation and dividing out unit factors. Each pivot uses a polynomial number of operations on $O(N)$-bit integers. There are polynomially many pivots and the term is fixed. This gives the claimed polynomial time bound. It is an existence result for each scalar individually, without an effective bound on the first suitable depth from an arbitrary description of a rank limit.

**Boundary.** The theorem excludes every arithmetic class unequal to a constant and every noncomputable ordinary scalar from the generated coefficient ring. It still permits ordinary computable irrational $2$-adics. Determining whether even one belongs to $B$ is a further question.
