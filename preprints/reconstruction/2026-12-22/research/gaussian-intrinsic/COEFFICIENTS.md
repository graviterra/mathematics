# One coefficient ring for the whole Gaussian chamber

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $D$ be the completed seven-reading rank diagram. The [chamber theorem](CHAMBER.md) identifies the probability space of intrinsic central projections as the chamber $X=\{x_1>x_2>x_3\}$ of ordered highest weights with its Gaussian density $\mu$. It places the center of the generated operator algebra inside the measurable functions on $X$ with values in the [arithmetic scalar ring](ARITHMETIC.md) $\Lambda$.

**Theorem.** There is a single closed unital subring $B\subseteq\Lambda$ such that
$$
             \boxed{\quad C(D)=Z(A(D))=L^0(X,\mu;B).\quad}             \tag{1}
$$
Use integrated rank distance and strongly measurable functions, equivalently limits of simple functions. The ring $B$ is exactly the arithmetic scalars whose **constant** graphs are generated globally. It can also be calculated by the same test on **one** regular highest-weight shape, for example equal positive gaps of size one. The answer is the same for every pair of positive gaps.

The ring $B$ is local. Its residue field $k_B$ is countable and every maximal subfield maps isomorphically onto $k_B$. For any field $K$ of characteristic zero,
$$
                K\hookrightarrow C(D)
                   \quad\Longleftrightarrow\quad K\hookrightarrow k_B . \tag{2}
$$
For finitely generated $K$, this is also the criterion for an invisible $K$-action in every faithful realization by [the realization theorem](RIGIDIFICATION.md). We do not compute $k_B$ here. In particular (2) does not assert that $\mathbb Q(t)$ embeds in the generated center.

The two main steps are a transfer from smaller to larger degrees by multiplication by a coordinate, and a reverse transfer from a doubled degree by a lift of the characteristic-two Frobenius map. Both use the polynomial model of the actual representations.

## 1. The test at a fixed shape

Put $M=\sqrt m$, $m=2N^4$, $R_N=\mathbb Z/2^N$. Work with the incidence ring
$$
          S_N=R_N[X_1,X_2,X_3,Y_1,Y_2,Y_3]\big/
                       (X_1Y_1+X_2Y_2+X_3Y_3).
$$
Write $V_{p,q}$ for its component of bidegree $(p,q)$ in $X,Y$. For positive real numbers $a,b$, take nonnegative integer sequences with $2p/M\to a$, $2q/M\to b$. In every lifted frame, monomials $X^\alpha Y^\beta$ have score vector $2(\alpha-\beta)/M$. The $X$ variables transform in the defining representation and the $Y$ variables in its dual. The omitted determinant twist adds a common constant to all three scores and is absorbed in the thresholds. Use the signed weighted cuts, finite rational operations and metric completion on these spaces, with ranks divided by
$$
                       N d_{p,q},\qquad
                   d_{p,q}=(p+1)(q+1)(p+q+2)/2.
$$
Call this diagram $D_{a,b}$. At each single shape total cuts add only zero and the full space, so use just centered weights, translating thresholds by the fixed total.

Let $B_{a,b}$ consist of the scalars $\gamma\in\Lambda$ whose graphs are in this local diagram. For $2^{-s_N}c_N$ with $s_N=o(N)$ and integral $c_N$, use the stage image of $v\mapsto(2^{s_N}v,c_Nv)$. The first component becomes invertible in the limit. This is the [arithmetic graph prescription](ARITHMETIC.md#2-scalar-sequences-and-arbitrary-graphs). Graph distance is twice scalar rank distance.

We recall three facts used below.

1. The [polynomial lattice comparison and nearby-shape estimate](CHAMBER.md#2-matching-nearby-shapes) show that changing $p,q$ by $o(M)$ does not change any limiting rank of a fixed finite term, even with additional arithmetic scalar graphs. Use of these polynomial lattices in place of the original copies costs $O(\log(m+1))=o(N)$ in denominator valuation.
2. A strip of width $\delta$ for a fixed nonconstant score has mass $O_{a,b,w}(\delta+1/M)$. The three integer pattern coordinates of [the highest-weight calculation](WEIGHTS.md#2-coordinates-with-logarithmic-denominators) have $O(M)$ choices each. A nonconstant linear form restricts one of them to $O(\delta M+1)$ choices, and there are order $M^3$ patterns. This also proves independence of integral lifts. Under a change congruent to the identity modulo two, terms using at least $N$ changed variables vanish. All others shift counts by $O(N)=o(M)$. A triangular change respecting the weighted flag preserves the cut directly. Two bases for the same weighted binary flag can first be aligned modulo two by such a block triangular change.
3. The [plane highest-weight cuts](WEIGHTS.md#3-the-plane-radius-is-generated) are available locally. Indeed the pattern pairs $(u,v)$ interlace a fixed $\lambda$ with gaps $p,q$, and $v\le w\le u$. The variables $u,v,u-v$ and $2w-u-v$ all satisfy the same strip estimate by pattern counting. The bin and divisibility proof uses precisely this continuity and the logarithmic lattice bounds. Here is additional detail on the opposite radius cut when working on a single irreducible. Use the rational contravariant pairing, obtained by embedding the irreducible in a rational tensor representation with its monomial pairing and restricting. The restriction is nondegenerate by positivity over the reals, and the adjoint of a matrix action is the action of its transpose. Pattern lines are orthogonal by the self-adjoint type and count projections. Normalize the squared norm of the top pattern to one. Along a pure move the ratio of squared norms is the reverse coefficient divided by the forward coefficient, since the two projected divided powers are adjoints. The bounded path and coefficient estimates of the pattern proof give valuation $O(\log m)$ in absolute value for all diagonal entries. Thus the pairing matrix and its inverse cost only $O(\log m)$ in the polynomial lattice too. Annihilation for this pairing in the rank limit is ordinary stage annihilation transported by the resulting invertible matrix. On each weight cut it gives the complementary set of weights in the inverse-transpose frame. Indeed the corresponding rational projectors are adjoint, and the cleared pairing and inverse have zero normalized denominator cost. Likewise pair-type projectors are self-adjoint. This supplies the complementary radius projection locally without presupposing the general complement theorem.

Thus for each complementary coordinate plane the extreme two-coordinate counts $u,v$ have both signs of their normalized cuts in $D_{a,b}$.

## 2. Propagation to larger gaps

We claim
$$
       a\le a',\quad b\le b'\quad\Longrightarrow\quad
                         B_{a,b}\subseteq B_{a',b'}.               \tag{3}
$$
First increase $p$ to $p'=p+k$ with $k\le p'/3$, leaving $q$ unchanged. Use each of the three embeddings
$$
               i_l:V_{p,q}\longrightarrow V_{p',q},\qquad
                                  f\longmapsto X_l^k f .
$$
Each is split integral. In a monomial basis excluding a factor $X_jY_j$ with $j\ne l$, it takes distinct basis elements to distinct basis elements. Such a basis follows by eliminating $X_jY_j$ with the incidence relation. The three images span by the pigeonhole principle applied to each monomial of $X$-degree $p'$.

**Each image is a generated subspace of the larger shape.** Use one common determinant twist large enough for both shapes, with highest weights $(c+p,c,c-q)$ and $(c+p',c,c-q)$. Restrict to the general linear group on the other two coordinates, fixing coordinate $l$. Multiplication by $X_l^k$ is equivariant. By the multiplicity-one interlacing rule its rational image consists exactly of the pair types
$$
                            u\le c+p'-k .
$$
The image is saturated by the split injection. The corresponding pair-type projector has denominator of order $O(\log m)$ by the lattice comparison. After clearing this denominator its integral image lies in the saturated subspace and contains that subspace multiplied by the same clearing power. Thus the two have identical limiting label. Section 1 gives the required cut, with the limiting threshold sufficient by continuity.

For a given input weighted flag choose an adapted binary basis containing the prescribed nonzero vector $e_l$. Insert it as the new basis vector at the first step of the flag containing it and complete adapted bases on the other steps. Lift that column by $e_l$ itself. In this frame multiplication by $X_l^k$ translates every score by a fixed amount, equal to $2k/M$ times the weight of its position. The source cut is therefore carried to the intersection of the image subspace with the correspondingly shifted target cut. Using the limiting shift changes the result by zero rank. Different inputs may use different lifts, as justified in Section 1.

All the source terms can now be interpreted on this image. For a preimage restrict the new domain to copies of the image, and use that same image for the whole unary space. This intertwines all the finite operations by injectivity, and scales distances by the dimension ratio, so also works for the completion. A scalar graph restricts to that scalar graph on the image since multiplication commutes with the injection. The sum of its three restricted graphs is the full target graph because the three images span. This step needs no graph in the old diagram for the injection itself.

The argument for $q'=q+k$ uses $Y_l^k$ and the adapted **dual** basis. The generated pair cut is $v\ge c-q'+k$ by the same interlacing rule. Finitely many increases with degree ratio strictly below $3/2$ suffice for arbitrary positive coordinatewise growth, with rounding harmless by Section 1. This proves (3).

## 3. An eight-copy doubling identity

For every $a,b>0$ the entire generated rank calculation is preserved on replacing $(a,b)$ by $(2a,2b)$ and doubling all centered thresholds. This includes any extra arithmetic scalar graphs, with the scalars unchanged. In particular
$$
                           B_{2a,2b}=B_{a,b}.                       \tag{4}
$$
Squaring all variables respects the incidence equation in characteristic two. A correction is needed over $R_N$.

Localize at $X_1$. Localization is injective since a normal monomial basis excluding $X_3Y_3$ shows $X_1$ is a non-zero-divisor. Set $A=X_2Y_2$, $C=X_3Y_3$ and make the substitution $\psi$ given by
$$
 \begin{aligned}
       X_i'&=X_i^2,\qquad Y_2'=Y_2^2,\qquad Y_3'=Y_3^2,\\
       Y_1'&=Y_1^2-2(A^2+AC+C^2)/X_1^2.
 \end{aligned}                                                     \tag{5}
$$
Indeed $(X_1Y_1)^2=(A+C)^2$, so $\sum X_i'Y_i'=0$ exactly. The coefficient ring is fixed. In every expansion at most $N-1$ correction factors contribute, since a product with $N$ factors of two is zero. Thus $X_1^{2N}\psi(f)$ belongs to the original incidence ring for every polynomial class $f$. Injective localization ensures independence of representatives.

For $\epsilon\in\{0,1\}^3$ define eight maps with common domain and target by
$$
 \begin{aligned}
       i_\epsilon &: V_{p,q}\longrightarrow V_{2p+2N+2,\,2q+1},\\
       i_\epsilon(f)&=
       X_1^{2N}X_1^2Y_3
          \left(\frac{X_2}{X_1}\right)^{\epsilon_1}
          \left(\frac{X_3}{X_1}\right)^{\epsilon_2}
          \left(\frac{Y_2}{Y_3}\right)^{\epsilon_3}\psi(f).
 \end{aligned}                                                     \tag{6}
$$
The factors following $X_1^{2N}$ and preceding $\psi(f)$ multiply to an ordinary monomial. Let $i$ be their sum from the direct sum of eight source copies.

**Split injectivity.** Reduce modulo two and work on the chart $X_1Y_3\ne0$. Localization at both variables is injective by the basis excluding $X_2Y_2$. The coordinates
$$
                  z_1=X_2/X_1,\quad z_2=X_3/X_1,\quad z_3=Y_2/Y_3
$$
are algebraically independent since the remaining ratio $Y_1/Y_3$ is eliminated by the incidence equation. After dividing by the common target monomial $X_1^{2p+2N+2}Y_3^{2q+1}$, the eight terms become
$$
                   z^\epsilon\left(\frac{f_\epsilon}{X_1^pY_3^q}\right)^2 .
$$
These polynomials have disjoint exponent parities. Their sum can vanish only if every $f_\epsilon$ vanishes. This proves injectivity modulo two. An odd maximal minor gives a left inverse over $R_N$. Also
$$
           \frac{8d_{p,q}}{d_{2p+2N+2,\,2q+1}}\longrightarrow1 ,
$$
because $p,q$ have positive limiting ratios to $M$ and $N=o(M)$. Thus the image has vanishing relative codimension.

**Weight control in every frame.** For any lifted coordinate $Z$, either a linear form in the $X$ variables or one in the $Y$ variables, (5) gives
$$
                        \psi(Z)=Z^2+2 R_Z/X_1^2
$$
with $R_Z$ an integral polynomial of bounded degree. This follows by expanding the square and using that $a^2-a$ is even for every integral coefficient. In a monomial of $p+q$ factors, choosing $j<N$ errors leaves the common multiplier $X_1^{2N-2j}$ after denominator clearing. Express all the remaining factors in the same lifted frame. Apart from the unmodified squares, the total number of variables in these terms is $O(N)$, including the multiplier in (6). Replacing the $j$ expected squares accounts for only $2j$ more. Thus each output weight vector differs from twice the input weight by $O(N)$ in count units. The homogeneous incidence relation has weight zero and leaves this bound unchanged.

For every fixed centered input, its repeated cut with an inward score strip of width $O(N/M)$ removed maps into the target cut at twice the threshold. The same holds for its complementary test. The strips have vanishing rank by Section 1. Since the input and output decompositions are complementary and $i$ has vanishing relative codimension, the image of the repeated cut and the target cut are at vanishing rank distance. Constant tests are exact on the image. The same conclusion for any arithmetic scalar graph follows by linearity and the vanishing missing dimension.

Sums, intersections and rational matrix images commute with $i$. For inverse images the defect is bounded by the missing dimension times the domain arity, by projection to the quotient by the image. Thus every fixed term has the same limiting rank after the substitution, by nonexpansion. The doubled thresholds exhaust all target thresholds. This proves the asserted diagram identity and (4).

## 4. The same ring at every regular shape

Any positive pair is coordinatewise dominated by a sufficiently high dyadic multiple of any other. Using (3) and (4) in both directions shows all $B_{a,b}$ coincide. Write $B$ for the result.

At a chamber point $x$ outside the countably many pure-total boundaries of the test list in [the local distance formula](CHAMBER.md#4-the-scalar-membership-test-is-local), the local diagram is exactly the one in Section 1 for $a=x_1-x_2$, $b=x_2-x_3$. Indeed translating the score vector by $x_2\mathbf1$ merely shifts all thresholds, and the rational test list is dense also locally by the strip estimate. Thus the infimum of local graph errors vanishes precisely on $B$, independently of the point. The distance formula and the scalar representation from [the chamber theorem](CHAMBER.md) prove (1). Since the scalar graph distance is twice operator distance and the local diagram is closed, $B$ is closed in $\Lambda$. The measurable inclusion identifies $B$ with the constant arithmetic graphs in $D$.

## 5. What is needed to recover a field

A member of $B$ invertible in $\Lambda$ is invertible in $B$ by swapping graph coordinates. All other members are nilpotent by [the arithmetic center theorem](ARITHMETIC.md#5-the-intrinsic-field-and-its-coefficient-fields), so $B$ is local and its maximal ideal is its intersection with the maximal ideal of $\Lambda$. Different residues have rank distance one. The local diagram is separable by the strip estimate and the countability of rational terms, so the residue field $k_B$ is countable.

The coefficient-field argument of the arithmetic theorem applies verbatim. A maximal subfield embeds into $k_B$. A transcendental element over its image can be lifted freely, and a missing algebraic element can be lifted by finitely many Newton corrections since the derivative is a unit in characteristic zero and the error is nilpotent. Either omission would contradict maximality. Therefore each maximal subfield maps onto $k_B$.

Every subfield of $C(D)$ is countable by the same distance argument using separability of $D_2$. Evaluate its countably many field identities on a common full-measure set in (1) and reduce modulo the maximal ideal. This embeds the field into $k_B$. Conversely lift such an embedding along a maximal subfield of $B$ and take constant sections. This proves (2).

The argument above does not need a comparison across different ring depths. The [depth comparison](DEPTH.md) addresses that extra step.
