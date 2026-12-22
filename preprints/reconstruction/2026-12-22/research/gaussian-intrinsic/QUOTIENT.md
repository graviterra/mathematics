# An intrinsic ring between finite graphs and their rank completion

**Graviterra · Gaussian flags and reconstruction · Written theorem**

Let $D_0$ be the finite tests over the old completed Gaussian labels using all graphs of an invisible division ring $K$ over central $B$ under [the amenability and size hypotheses](SCALAR-MODULES.md). Put $D_1=\overline{D_0}$ in rank. Use the [original model](HULLS.md) $W$ carrying the action in a complete ranked extension. Put
$$
      S=A\otimes_B K,\qquad P=\text{graph algebra of }D_0,\qquad
      C=\text{graph algebra of }D_1 .
$$
We identify elements of $C$ with their interpretations in this reference model. Write $G_0$ for the old Gaussian automorphisms commuting with the named $K$-action. Equivalently $G_0$ is the automorphism group of the concrete $D_0$. For the original shear take $K=B(t)$ with $t=U$. The symbols $P,C$ then describe successively using that one new graph finitely many times and allowing rank limits.

**Theorem.** The algebra $Q$ of total graphs which are arbitrary intersections of finite tests has the following intrinsic descriptions:
$$
\boxed{\qquad
 Q=Q_{\max}^{\,l}(S)=Q_{\max}^{\,l}(P)
   =\operatorname{End}_S(W)'=G_0'
   =\{c\in C:I_c\text{ is essential in }{}_S S\},\quad
        I_c=\{a\in S:ac\in S\}.\quad}                               \tag{1}
$$
The two commutants are taken in **all rational endomorphisms** of $W$. This is precisely the algebra of completed graphs whose **actual operators** are determined by the finite observations. In the shear case also $Q=Q_{\max}^{\,l}(A[t])$ and
$$
                   S\ \subsetneq\ P\ \subsetneq\ Q\ \subsetneq\ C.       \tag{2}
$$
Here $Q$ is dense in $C$ for rank. Its left module is the injective envelope of $S$ and it is regular and left self-injective. This last algebraic completeness is different from rank completeness.

We use the standard maximal left ring of quotients for nonsingular rings. For the rational hull convention and its left-right counterpart see Gangyong Lee, [On Utumi rings](https://icra21.sjtu.edu.cn/Lee.pdf#page=21). Below we verify the identifications and ring structure directly.

## 1. Essential left ideals seen as tests

Let $R$ be $S$ or $P$. For the shear it may also be $A[t]$, since clearing a common nonzero scalar denominator leaves the kernel of a row unchanged. Every finite label is an intersection of kernels of rows over $R$ by [the row-kernel theorem](NONAMBIENT.md#5-all-finite-predicates-are-intersections-of-row-kernels). In particular for a matrix over $R$ its image is the intersection of the kernels of the $R$-rows killing that matrix. All these statements are literal on the chosen full interpretation.

For a left ideal $I\subseteq R$ we have
$$
              I\text{ essential}\quad\Longleftrightarrow\quad
                              \bigcap_{a\in I}\ker a=0 .             \tag{3}
$$
Here essential means meeting every nonzero left ideal nontrivially. If the intersection contains a nonzero completed label $L$, choose $b\in A$ taking $L$ onto an old summand $pW\ne0$ with $pb=b$ by [old transversality](NONAMBIENT.md#3-exact-transversality-by-old-maps). Any element of $Rb$ in $I$ kills $L$ so is zero. This proves one direction since the intersection is itself a completed label.

Conversely if $I$ misses $Rb$ for some $b\ne0$, take any finite column $M$ of elements of $I$. A row killing the stacked column $\binom M b$ must kill its two blocks separately. By the image test above, the image of the stack is the product of the two images. Thus $r(M)+r(b)\le1$. Every finite intersection of kernels for $I$ has rank at least $r(b)>0$, and so does their meet. This proves (3).

In particular $C$ is a nonsingular left $R$-module. An essential left ideal killing $c\in C$ would kill its image. This also gives left nonsingularity of $R$.

## 2. Computing the maximal left ring

A graph of $c\in C$ is an intersection of finite labels precisely when it is the common kernel of its annihilating $R$-rows. In fact the intersection of the kernels of all these rows is exactly its [finite hull](HULLS.md). These rows have the form $(-ac,a)$ with $a\in I_c^R=\{a\in R:ac\in R\}$. Their simultaneous equations give the graph exactly when the common vertical kernel is zero. This proves the last equality in (1) for each $R$ by (3).

Here are full algebraic details. As a left $R$-module $C$ is injective. Indeed $C$ itself, with left multiplication, realizes the complete diagram $D_1$ by [the module theorem](MODULES.md#2-the-metric-and-the-exact-representation-theorem), which applies by old complements, and has literal meets and coset compactness. For any homomorphism $f:I\to C$ on a left ideal, solve $ac=f(a)$ for $a\in I$. Finite lists are solvable by the image test in Section 1, since all row relations hold on the prescribed outputs. The intersection identity for the image in the reference holds also in the regular model $C$ by literal meets. Coset compactness gives the simultaneous solution, and right multiplication by it extends $f$. The [ideal extension argument](INJECTIVE.md#1-polynomial-equations-detect-the-exact-image) proves injectivity.

Take an injective summand $E\subseteq C$ containing $R$ essentially, by the [essential extension construction](INJECTIVE.md#4-a-summand-having-every-finite-rank-and-the-wrong-conjugacy-class). This is valid because $C$ is nonsingular over $R$. If $c\in E$, the ideal $I_c^R$ is essential by testing each nonzero left ideal $J$. Either $Jc=0$, or $Jc$ meets $R$ nontrivially. Conversely if $I_c^R$ is essential, it kills the component of $c$ in the complement of $E$, which therefore vanishes. Thus $E=Q$.

For $c,d\in Q$, the intersection of their two essential domains is essential, giving $c+d\in Q$. The subset of $I_c^R$ where $ac\in I_d^R$ is also essential. Indeed the inverse image of an essential submodule under a module map is essential, by the same zero-image or nonzero-intersection argument. This gives $cd\in Q$. The resulting ring is the maximal left ring of quotients. Explicitly, each map $I\to R$ on an essential left ideal is right multiplication by a unique $c\in Q$, by injectivity and nonsingularity. Two such maps agree on an essential ideal exactly when they give the same $c$. Addition and successive right multiplication on their common domains give the operations just checked. Equivalently the rational hull is the entire injective envelope here, since any $R$-endomorphism of that envelope killing $R$ vanishes by nonsingularity.

The ring is left self-injective. A $Q$-linear map from a left ideal of $Q$ to $Q$ extends by $R$-injectivity to an $R$-linear endomorphism $f$ of $Q$. For $c\in Q$ the ideal $I_c^R$ kills $f(c)-cf(1)$, proving $Q$-linearity. For regularity, kernels and images of maps in $Q$ belong to $D_\cap$. Indeed intersections of finite labels are decreasing rank limits of finite labels, and all the rational operations preserve such limits by continuity and monotonicity. Split the kernel and image by old complements. The inverse on the complementary domain, extended by zero along the complementary range, again has graph in $D_\cap$. It is a generalized inverse in $Q$.

## 3. Automorphisms already detect this ring

Use $R=S$. Every $S$-linear map on $W$ preserves the old predicates, since they are old matrix idempotent images. It preserves the named graphs by commutation. Thus it preserves all finite predicates by inclusion and every intersection of them. In particular it commutes with $Q$. This proves
$$
                           Q\subseteq\operatorname{End}_S(W)'
                                      \subseteq G_0' .
$$
For the reverse inclusion let $T$ be a rational endomorphism commuting with $G_0$. By [the reference envelope](INJECTIVE.md#6-the-simultaneous-version-for-arbitrary-amenable-scalar-actions), $W$ is injective and nonsingular over $S$ and contains two independent free vectors $w_1,w_2$ over $S$. One may split
$$
                             W=E_1\oplus E_2\oplus H
$$
where each $E_i$ is the injective envelope of $Sw_i$. For instance extend the inclusion of $Sw_1\oplus Sw_2$ to the finite direct sum of its envelopes by injectivity of $W$. That inclusion is essential in the sum of envelopes, so the extension is injective and splits. Essentiality here follows by first multiplying any nonzero pair into the first prescribed submodule on the first coordinate, retaining a nonzero pair, then doing so on the second.

The automorphisms that change sign on any one summand force $T$ to preserve each summand. The map $q\mapsto qw_1$ on $Q$ identifies it with $E_1$. Indeed every endomorphism over $S$ commutes with $Q$, including projection onto $E_1$. The map is injective on $S$ and hence on $Q$ by essentiality. Its image splits by $S$-injectivity and contains $Sw_1$, so equals $E_1$. Choose the unique $c\in Q$ with $Tw_1=cw_1$.

For each $v\in E_2\oplus H$, extend $w_1\mapsto v$ to an $S$-map $b:E_1\to E_2\oplus H$ using injectivity of the target. Extend by zero on the target. Then $1+b\in G_0$ since $b^2=0$, whence $T$ commutes with $b$. So
$$
                        Tv=bTw_1=bcw_1=cv .
$$
In particular $Tw_2=cw_2$. Reversing the roles gives $T=c$ on $E_1$ as well. This proves (1) without any graph assumption on $T$. It also explains why using only bijections suffices in the original realization.

## 4. Strictness

The [exact degree theorem](DEGREE.md#5-exact-separation-between-three-coefficient-rings) supplies an element of $P\setminus S$ by using $1/(t-j)$ on countably many disjoint chamber events. It supplies an element of $Q\setminus P$ by using $t^j$ there. Each individual equation can be imposed after projection to its event, and their countable intersection is the full graph. All central elements of $C$ belong to $Q$ by this same argument and the [enlarged center theorem](ENLARGED-CENTER.md).

For $Q\ne C$ when $[K:B]=\infty$, the [support-range theorem](HULLS.md) gives a completed label outside $D_\cap$. For example use the unary support of a vector of full finite hull and completed rank strictly between zero and one. An idempotent projecting onto that label along an old complement cannot be in $Q$, since $D_\cap$ is closed under projection. Density of $Q$ follows already from [density of $P$](COMPLETION-MAP.md#1-the-algebra-of-finite-graphs-is-dense). This proves (2).

The projection argument also gives a description in every arity. The fixed labels are precisely the images of idempotent matrices over $Q$. Indeed every intersection label has an old complement and its associated projection has graph given by intersection-label operations. The matrix entries inherit the same property. Conversely these idempotent images are themselves intersection labels.
