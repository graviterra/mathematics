# Amenable division rings and the dyadic scalar extension

**Graviterra · Gaussian flags and reconstruction · Written proof**

Write $\mathcal M_{\mathbb Q}$ for the [dyadic rank completion](DYADIC.md). The following results describe which commutative fields it accommodates, and a wider sufficient condition for division rings. All homomorphisms of algebras are unital. Rings in this note need not be commutative.

**Theorem.** Let $R$ be a countable rational algebra without zero divisors. Suppose that for every finite set $S\subset R$ and every $\epsilon>0$ there is a nonzero finite-dimensional rational subspace $W\subset R$ with
$$
              \dim(W+\textstyle\sum_{x\in S}xW)\le(1+\epsilon)\dim W.
                                                                    \tag{1}
$$
Then $R$ embeds in $\mathcal M_{\mathbb Q}$ with every nonzero element a unit. Any two such embeddings are approximately conjugate by invertible rational matrices. Explicitly, for every finite $S$ and tolerance $\epsilon>0$ there is a single invertible matrix $C$ in the dyadic union such that
$$
                  d(C\rho(x)C^{-1},\tau(x))<\epsilon
                        \qquad(x\in S).
                                                                    \tag{2}
$$
Consequently they give identical ranked extensions over arbitrary old predicates interpreted on repeated copies, as detailed in Section 4. The conclusion is approximate conjugacy on finite tests. It does not supply a single conjugator for the whole algebra.

In particular, a characteristic-zero field embeds in the dyadic rank completion **if and only if it is countable**. Necessity follows from separability and mutual distance one between distinct members of a division subring. For sufficiency take the spans of monomials of degree at most $n$ in the members of $S$. The dimensions grow at most polynomially, so ratios between successive dimensions have lower limit one.

A division ring satisfying (1) is called algebraically left amenable over $\mathbb Q$. The argument below gives a direct packing proof over the infinite ground field $\mathbb Q$. For background see [Elek on linear tilings of representations over finite fields, Section 8](https://arxiv.org/pdf/1406.5032#page=16), [Elek on hyperfinite representations, Sections 7 and 9](https://arxiv.org/pdf/1512.03959#page=19), including the finite-field setting, and [Jiang and Li on Sylvester ranks of amenable extensions, Sections 6 and 7](https://arxiv.org/pdf/2002.12522#page=18). The formulation here includes a uniformity condition on rational linear combinations in the finite approximations. Pointwise convergence on a countable list of coefficients alone would need additional justification at that step.

## 1. A packing lemma

Let $W,G,V$ be rational vector spaces of finite dimensions $d,g,m$, with $d>0$. Suppose $T:W\times G\to V$ is bilinear and for every $w\ne0$ the map $T(w,-)$ has kernel of dimension at most $k$. Then there are $v_1,\dots,v_b\in G$ such that
$$
           W^b\longrightarrow V,\qquad (w_i)\longmapsto\sum_i T(w_i,v_i)
$$
is injective and
$$
                             bd\ge g-k-d+1.                      \tag{3}
$$

To prove this, take a maximal such collection, with joint image $H$ of dimension $h=bd$. For each $v\in G$ write $A_v:W\to V/H$ for the map $w\mapsto T(w,v)+H$. Choose $v$ of maximum rank $r$. By maximality $r<d$. For every $u\in G$,
$$
                    A_u(\ker A_v)\subseteq\operatorname{im} A_v .
$$
Indeed choose bases putting $A_v$ in the form of an identity block of size $r$ and zeros elsewhere. Every $(r+1)$-minor of $A_v+tA_u$ vanishes identically since the rational field is infinite. The linear coefficients of the minors adjoining one row and column to the identity block are the entries in the lower right block of $A_u$. The inclusion also holds when the displayed image is all of $V/H$.

Take $0\ne w\in\ker A_v$. The whole image $T(w,G)$ has dimension at most $h+r$ by the inclusion. It has dimension at least $g-k$ by hypothesis. Hence $h\ge g-k-r\ge g-k-d+1$, as required.

## 2. Approximate representations have matching blocks

A finite approximation will be a rational linear map $A:R\to M_m(\mathbb Q)$. Consider sequences of such maps with sizes tending to infinity satisfying
$$
\begin{aligned}
      d(A(1),I)&\longrightarrow0,\\
      d(A(x)A(y),A(xy))&\longrightarrow0
                            &&\text{for each fixed }x,y\in R,\\
      \sup_{0\ne w\in W} \frac{\dim\ker A(w)}{m}&\longrightarrow0
                            &&\text{for each fixed finite-dimensional }W\subset R
                                  \text{ of positive dimension.}
\end{aligned}                                                       \tag{4}
$$
Here and below $d$ on matrices means normalized rank distance. These conditions are preserved by arbitrary positive repetitions of each matrix on the diagonal.

Fix a finite $S\subset R$ and $\delta>0$. Choose $W$ from (1) so that
$$
          W_0=\{w\in W:xw\in W\text{ for all }x\in S\},
                 \qquad \dim W_0\ge(1-\delta)\dim W.
$$
This follows by taking $\epsilon<\delta/(1+|S|)$ and bounding the separate codimensions by (1). Let $G\subseteq\mathbb Q^m$ be the subspace on which
$$
                A(x)A(w)v=A(xw)v\qquad(x\in S,\ w\in W)
$$
holds. It suffices to impose the equations on a basis of $W$. Thus $g=\dim G=m-o(m)$ by (4). Apply the packing lemma to $T(w,v)=A(w)v$, with $k=o(m)$ by uniformity in (4). It gives copies of $W$ in direct sum occupying all but $o(m)$ dimensions. On each copy the restriction of $A(x)$ to the copy of $W_0$ acts precisely by $w\mapsto xw$ into that copy of $W$.

Compare any two sufficiently late approximations from one or two such sequences, repeated to a common size. Use the smaller number of packed copies, identifying them by the chosen coordinates in $W$ and extending to an arbitrary linear isomorphism of the ambient spaces. This conjugates the two actions on each tested $x$ up to normalized rank at most
$$
                            \delta+o(1).
$$
The error is uniform in the repetitions because the losses in (4) are unchanged and the term $(d-1)/m$ in (3) only decreases upon repetition. Thus for every tolerance, any two sufficiently late approximations can be compared in this way.

## 3. Building the embedding and proving uniqueness

List $R$ in an increasing sequence of finite sets with union $R$. Apply (1) with tolerances tending to zero sufficiently fast to get spaces $E_j$ on which each fixed finite list of left multiplications maps a subspace of relative dimension tending to one back into $E_j$. Choose rational linear projections $\pi_j:R\to E_j$ restricting to the identity. Use
$$
                       a_j(x):v\longmapsto\pi_j(xv)
                               \qquad (v\in E_j).
$$
The multiplicative identity $a_j(x)a_j(y)v=a_j(xy)v$ holds whenever $yv\in E_j$. For a fixed finite-dimensional $W$, the space of $v$ with $Wv\subseteq E_j$ has relative dimension tending to one by applying the construction to a basis. All nonzero $w\in W$ act injectively there by the absence of zero divisors. These are the uniform estimates in (4).

Repeat these approximations in sufficiently large strictly increasing dyadic sizes, filling a remaining part of dimension less than $\dim E_j$ with zeros. Require this remaining fraction to tend to zero. The resulting maps satisfy (4) even if the original dimensions were bounded.

Use Section 2 to choose a subsequence so that each successive pair can be matched with error less than $2^{-j}$ on the $j$th finite set, the smaller size repeated to the larger. Recursively choose the basis at the larger size to match the previously chosen basis at the smaller size. For every $x\in R$ the resulting matrices are Cauchy in the dyadic system. The limits are linear and multiplicative and preserve one by (4) and continuity. Every nonzero $x$ has limiting normalized rank one, hence is a unit by [the finite inverse argument](DYADIC.md#1-one-pair-with-cubing).

Conversely, let $\rho$ be any such embedding. Take finite dyadic approximations to the images of members of a rational basis of $R$, on successively longer initial lists with errors tending to zero, extending each map linearly and sending unused basis vectors to zero. Increase matrix sizes by repetitions as necessary. Pointwise convergence gives the first two conditions of (4). For any fixed finite-dimensional $W$ with basis $w_1,\ldots,w_d$,
$$
                    \sup_{w\in W}d(A(w),\rho(w))
                         \le\sum_{j=1}^d d(A(w_j),\rho(w_j)).
$$
This uses the invariance of rank under nonzero rational scaling. Every $\rho(w)$ for $w\ne0$ has rank one in the normalized scale. This proves the last condition. Comparing the approximations of two embeddings by Section 2, then using the triangle inequality and rank invariance under conjugation, proves (2).

## 4. Interpretation with old labels

Take any realized rational ranked diagram $D$ of mass one. On $2^k$ copies repeat every old distinguished predicate, dividing ranks by $2^k$. Allow all rational matrices on the copy indices, as distinguished graphs. Repetition of these whole diagrams preserves operations and ranks. Form the union under repetition and take its metric completion. It is realizable by the [tuple construction for rank limits](EXTENSION.md#3-realize-the-rank-limit), or by first embedding the union isometrically in that construction along the successive sizes and closing there.

The rank distance between the graphs of two rational matrices is twice their normalized matrix rank distance. This follows by computing the graph intersection on the kernel of their difference. Thus the completion contains the graphs of all members of $\mathcal M_{\mathbb Q}$, with graph equations retained by continuity. Its units preserve every old predicate setwise. At a finite stage every rational matrix acts by inclusion, which passes to the limit by continuity, and the inverse supplies the reverse inclusion.

For any embeddings in the theorem, (2) identifies the ranks of all finite tests with named operators and old predicates. Indeed a rational change of copy coordinates preserves all repeated old predicates. Replacing any graph by a graph at distance $2\epsilon$ changes a term rank by at most $2\epsilon$ per occurrence by nonexpansion. Taking $\epsilon$ arbitrarily small proves equality. Intersections give all distances between terms, and the matching extends isometrically to their completions.

This uniqueness concerns embeddings in the dyadic extension. A scalar already named in a different extension can obey additional relations with old labels. For a broader statement that allows arbitrary distinguished graphs, the center must be tracked as in Section 6.

## 5. Examples with noncommuting operators

Suppose $K$ is a countable field of characteristic zero and $\alpha_1,\alpha_2,\ldots$ are commuting automorphisms. The skew Laurent algebra
$$
          R=\left\{\sum_a c_a z^a:c_a\in K,\ a\in\mathbb Z^{(\mathbb N)},
                     \text{ finite support}\right\},
             \qquad z^a c=\alpha^a(c)z^a
$$
has no zero divisors by the leading term in a lexicographic order on any finite list of coordinates. It satisfies (1). To see this, for a finite list of left multipliers use $r$ coordinates containing all exponents. Put $B=[-m,m]^r\cap\mathbb Z^r$, and choose $d$ bounding the absolute values of the exponents of all the multipliers. For a rational subspace $E\subset K$ take
$$
                             W=\bigoplus_{b\in B} z^b E .
$$
Multiplication on the left by a term $c_a z^a$ sends $z^b E$ into
$z^{a+b}\alpha^{-(a+b)}(c_a)E$. First take $m$ large so that the ratio $((2m+2d+1)/(2m+1))^r$ is near one. Then choose $E$ satisfying (1) in $K$ for the finitely many displayed transformed coefficients. The dimension expansion of $W$ is bounded by the product of this box ratio and the expansion of $E$. Both can be arbitrarily close to one.

The right fractions form a division ring by the [common-multiple argument](DYADIC.md#4-the-division-ring). Each embedding above extends to those fractions by inverses. Approximate conjugacy extends by the same operations, since inverses of units preserve rank distance. This supplies arbitrary countable difference-field systems, including automorphisms acting on algebraic coefficients. A single injective field endomorphism is included by first passing to the direct limit of its repeated copies, where it becomes invertible. The countable cubing examples also have direct permutation models in [the grid construction](DYADIC.md).

## 6. Arbitrary ranked extensions over a prescribed center

Let $\Delta$ be a characteristic-zero division ring, let $Z$ be its center, and suppose (1) holds for finite-dimensional spaces **over $Z$**. Countability is unnecessary here. Consider any extension of $D$ by distinguished graphs of $\Delta$ with the nonzero elements preserving every old predicate diagonally. Then the completed ranked diagram generated by these graphs and $D$ is determined by the abstract division ring and the placement of the central field, meaning the ranked diagram $D[Z]$ with all its labels.

This extends the [commutative-subfield calculation](DIFFERENCE.md#6-general-form-and-scope) to simultaneous use of noncommuting elements. Write $V$ for the vector space of the extension. For a distinguished $X\in D[Z]_a$ and a $b\times a$ matrix $P$ over $\Delta$, take any finite-dimensional nonzero $Z$-space $W\subset\Delta$. Let $W'$ contain $W$ and all $P_{ij}W$, and put $s=\dim_Z W$, $s'=\dim_Z W'$. On coefficient positions form
$$
             W\otimes_Z X\longrightarrow W'\otimes_Z V^b
$$
by left multiplication with the entries of $P$. In bases of $W,W'$ this is a matrix over $Z$ on $s$ copies of $X$. Its image rank $\phi(W)$ is determined by $D[Z]$ and independent of the choices.

For a basis $w_1,\dots,w_s$ of $W$, choose units $g_i\in\Delta$ making
$$
                         (g_i w_j g_i^{-1})_{i,j=1}^s
$$
invertible by the [conjugation lemma](DIFFERENCE.md#6-general-form-and-scope). All units from $\Delta$ preserve $D[Z]$ since they commute with $Z$. On input lists this matrix is therefore an isomorphism of $X^s$, its inverse also having entries in $\Delta$. On output lists evaluate by the same conjugations on an extended basis of $W'$. This is surjective with kernel rank $b(s'-s)$. In row $i$ the resulting map on evaluated inputs is $g_i P g_i^{-1}$, in that order, since
$$
           g_i(P_{kl}w_j)g_i^{-1}=(g_i P_{kl}g_i^{-1})(g_i w_j g_i^{-1}).
$$
Consequently, writing $r(P|_X)$ for the actual image rank,
$$
                s\,r(P|_X)\le\phi(W)\le s\,r(P|_X)+b(s'-s).
$$
By (1) we may take $s'/s$ arbitrarily close to one. This proves
$$
                      r(P|_X)=\inf_{W\ne0}\frac{\phi(W)}{\dim_Z W}.
$$
The [projected-kernel formula](SPECIALIZATION.md#3-every-finite-construction-reduces-to-two-pencils) now gives every term rank. It only uses equations on products of domains, with the order of operator multiplication retained. Distances and completion follow as before.

In particular when $Z=\mathbb Q$ this uniqueness requires just $D$ and the abstract division ring. Existence for countable $\Delta$ under that same hypothesis follows from Sections 1–4.

## 7. Changing the central ground field

In Section 6 the amenability hypothesis over $Z$ is equivalent to (1) over $\mathbb Q$. In fact, for any finite set $S\subset\Delta$ containing $1$, let $SW$ denote the linear span of the products. Then
$$
      \inf_{0\ne W\text{ finite over }\mathbb Q}
                        \frac{\dim_{\mathbb Q} SW}{\dim_{\mathbb Q} W}
          =
      \inf_{0\ne W\text{ finite over }Z}
                        \frac{\dim_Z SW}{\dim_Z W}.                \tag{5}
$$
For the inequality from left to right, take a finite $Z$-space $W$ and choose bases of $W,SW$. Multiplication by elements of $S$ uses finitely many coefficients in $Z$. Take a finite rational space $E\subset Z$ whose expansion by all these coefficients is at most $1+\epsilon$, possible by the monomial argument. Replace $W$ by the sum of the copies of $E$ along its basis. The resulting rational expansion ratio is at most $(1+\epsilon)\dim_Z(SW)/\dim_Z W$.

In the other direction start with a nonzero finite rational space $W$. Replace it by a nonzero subspace minimizing the rational ratio among its subspaces, and call this ratio $u$. The minimum exists since both dimensions are bounded integers. The function $f(H)=\dim_{\mathbb Q} SH$ is submodular, since $S(H+J)=SH+SJ$ and $S(H\cap J)\subseteq SH\cap SJ$. Each nonzero central multiple $zW$ has ratio $u$, and all its nonzero subspaces have ratio at least $u$. Hence adjoining $zW$ to any space $H$ increases $f$ by at most $u$ times the increase in dimension, by submodularity on $H,zW$. For every finite rational $E\subset Z$ this gives
$$
                            \dim_{\mathbb Q} E(SW)
                                \le u\dim_{\mathbb Q} EW .
$$
Put $a=\dim_Z ZW$, $b=\dim_Z Z(SW)$. Taking $b$ independent elements of $SW$ over $Z$ bounds the left side below by $b\dim_{\mathbb Q} E$. Use $a$ independent members of $W$ as a basis of $ZW$ and express a rational basis of $W$ in it. Take $E$ with expansion by the finitely many resulting central coordinates at most $1+\epsilon$. Then $\dim_{\mathbb Q} EW\le a(1+\epsilon)\dim_{\mathbb Q} E$. This gives $b/a\le u$ on letting $\epsilon$ decrease to zero. Since the minimizing replacement only decreased the initial ratio, this proves (5).

Thus for any countable division ring left amenable over its center, the dyadic extension provides existence, and prescribing the central ranked extension determines all the joint ranks among arbitrary extensions where the required operators have distinguished graphs and preserve the old labels.

## 8. Existence over the prescribed center

There is an existence statement matching Section 6, without a countability restriction. Let $\Delta$ be left amenable over its center $Z$ of characteristic zero. Take any realized ranked extension $D[Z]$ by the central field, with every nonzero field element preserving the old predicates setwise. Then $D[Z]$ extends to a ranked diagram with all the operator graphs of $\Delta$ and the given central interpretation on labels. The generated extension is unique up to the label-preserving isomorphism of Section 6. The underlying rational vector space may change.

To prove existence, index stages by finite subsets $B\subset\Delta$ and positive integers $n$, directed by inclusion and increasing $n$. Use (1) over $Z$ to find a nonzero finite-dimensional space $W$ with a subspace $W_0$ of relative dimension at least $1-1/n$ such that $BW_0\subseteq W$. Choose a $Z$-linear projection $\pi:\Delta\to W$ restricting to the identity on $W$. At this stage put
$$
                         A(x)w=\pi(xw)\qquad(x\in\Delta).
$$
Use a $Z$-basis of $W$ to read $A(x)$ as a matrix on repeated copies of $D[Z]$, normalizing by $\dim_Z W$. Coefficients have distinguished graphs by hypothesis. The map $x\mapsto A(x)$ is additive, preserves one, and sends each $z\in Z$ to the scalar matrix $zI$. For $y\in B$, the equality $A(x)A(y)=A(xy)$ holds on $W_0$ for every $x$. Its rank defect on the repeated diagram is at most $1/n$, by elimination of matrices over $Z$. Each $A(x)$ preserves each repeated old predicate by inclusion.

Take the [rank limit and its tuple realization](EXTENSION.md#3-realize-the-rank-limit) along any ultrafilter containing the tails. Repeated predicates and the central graphs retain all their original ranks and operations. All ring identities hold in the limit, and the identity is nonzero. Graphs of nonzero elements consequently have inverses, giving equality on all old predicates. This proves the existence assertion.

The same uniqueness proves ordinary convergence of every finite term rank in these stages. A failure of convergence to the determined rank would give a cofinal family of bad stages and hence an ultrafilter containing the tails and those stages, contradicting Section 6.

If the center has yet to be placed, the [field extension construction](EXTENSION.md) with identity endomorphism on $Z$ supplies one choice. Section 8 concerns the ability to enlarge a ranked diagram, while [the multiplicity question](MAXIMAL.md) imposes extra requirements when the vector space itself has to stay fixed.
