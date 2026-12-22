# The rank of a generic scalar is determined by the old observations

**Graviterra · Gaussian flags and reconstruction · Written proof**

The seven-reading shear satisfies a stronger condition than transcendence over $\mathbb Q$. Even with every old distinguished subspace available as a parameter, the rank of **every finite test involving the shear** can be calculated from observations at ordinary rational scalars. Moreover, a single bound controls the sum of the errors over all distinct rational specializations.

## 1. The result

Let $D$ be a mass-one rational ranked diagram of distinguished subspaces in every finite arity. Include all finite rational sums, intersections, images and preimages, with strictly increasing modular rank and the usual rank-nullity rule. Work in a rank-preserving extension containing graphs of the additional operators under consideration. A formula $A(t)$ uses old distinguished subspaces, rational operations, and $h$ occurrences of the one new graph $y=tx$. Count repeated uses separately after expanding abbreviations.

There is a number $r_{\rm gen}(A)$ defined entirely from $D$. For **every** sequence of distinct rationals $q_i$,
$$
 r_{\rm gen}(A)=\lim_{i\to\infty}r(A(q_i)),\qquad
 \sum_{q\in\mathbb Q}\left|r(A(q))-r_{\rm gen}(A)\right|\le h.    \tag{1}
$$
In particular, the average over any $k$ distinct rational scalars has error at most $h/k$. No bound on the complexity of the old subspaces appears.

Suppose $U$ belongs to a field of graph-defined operators acting diagonally on the old subspaces and fixing each setwise for nonzero scalars. Assume there are infinitely many distinct elements $U_i$ in this field, each conjugate to $U$ by a rank-preserving rational bijection that fixes every old subspace diagonally. Then
$$
 \boxed{\qquad r(A(U))=r_{\rm gen}(A)\qquad}                    \tag{2}
$$
for every such formula. In particular this holds for the original shear with $U_i=U^{3^i}$. The conjugators need only preserve ranks of the expressions in question. They need not normalize the whole field onto itself.

In a ranked diagram a map with distinguished graph has distinguished image and kernel, and their ranks add to the rank of its domain. Project the graph to the first and second coordinates to see this. A distinguished linear isomorphism between distinguished subspaces therefore preserves ranks of distinguished subspaces, including on finite products.

**Relation to prior work.** [Jiang and Li, Section 9, especially Proposition 9.6](https://arxiv.org/pdf/2002.12522#page=38) prove the limit along distinct specializations for polynomial matrices under Sylvester rank functions. They also credit the regular case to Jaikin-Zapirain. Our argument treats the distinguished subspaces themselves as possible domains, keeps the absolute error for projected kernels within the single budget $h$, and proves that this particular operator orbit realizes that limit. We make no claim of priority for the specialization principle.

## 2. The interpolation bound

Let $X$ and $Y$ be distinguished subspaces in possibly different arities. Consider a pencil $P(t)=P_0+tP_1$ of distinguished maps $X\to Y$ that are linear over the acting field. The field $\mathbb Q$ suffices for the first part. Write $r(P)$ for image rank.

For each positive integer $k$, multiply coefficient lists of length $k$ by the pencil. This is the block map $X^k\to Y^{k+1}$ with components
$$
       P_0 x_0,\quad P_0x_j+P_1x_{j-1}\ (1\le j<k),\quad P_1x_{k-1}.
$$
Denote its rank by $R_k$. For any $k$ distinct field elements $a_i$,
$$
 \sum_{i=1}^k r(P(a_i))\le R_k
       \le \sum_{i=1}^k r(P(a_i))+r(P_1).                       \tag{3}
$$
Indeed evaluation at these points is an isomorphism on input coefficient lists by the Vandermonde matrix. The evaluation of the output thus has image the product of the individual images. The kernel of evaluation on output lists injects into its top coefficient, since a polynomial of degree below $k$ vanishing at all $k$ points is zero. For outputs of the block map that coefficient lies in $\operatorname{im}P_1$. All evaluations and the inverse on input lists have distinguished graphs by field arithmetic. Rank-nullity proves (3).

For any single $a$ we also have
$$
                             R_k\ge k\,r(P(a)).                  \tag{4}
$$
Change the polynomial variable to $t=a+s$ on input and output. These are invertible triangular coefficient changes, and the block map has diagonal $P(a)$ on its first $k$ rows. Restrict the domain successively to lists with the first $j$ coefficients zero. The image for $j$ projects onto $\operatorname{im}P(a)$ in row $j$, and the image for $j+1$ is in that projection's kernel. Addition over $j=0,\ldots,k-1$ gives (4) without choosing any complement.

Let $s$ be the supremum of $r(P(a))$ over the field. Combining (3) and (4) gives
$$
                  \sum_{a\in F}\big(s-r(P(a))\big)\le r(P_1)      \tag{5}
$$
for every finite subset $F$ of the field. Along **any** infinite list of distinct arguments, ranks converge to $s$. Thus even when the field is larger, $s$ already equals the supremum over $\mathbb Q$. If the $P_i$ are preserved under the conjugations of Section 1, the ranks at all $U_i$ equal the rank at $U$, so this rank is $s$. Rational specialization in this last argument refers to the chosen pencil, including its old coefficient maps.

The coefficient bound is sharp for a pencil. For $P(t)=(t-a)I$ with rational $a$, the loss at $a$ equals the rank of $P_1$.

## 3. Every finite construction reduces to two pencils

A term specifies possible outputs by existentially quantified linear equations and membership in old relations. Introduce separate variables for each intermediate value. For sums use two witnesses adding to the output. For intersections impose both conditions. For images introduce preimages, and for inverse images impose the image condition. Introduce two unary variables for each occurrence of the added graph and require $y-tx=0$.

Take $X$ to be the product of the old predicates on distinct variable blocks and whole spaces for unrestricted variables, incorporating any identifications by rational equations. Let $P(t)$ be the list of equations, and let $B$ select the output variables. The possible outputs are $B(\ker P(t))$, so
$$
                       r(A(t))=r\binom{P(t)}{B}-r(P(t)).          \tag{6}
$$
This follows by subtracting the dimension of the common kernel from that of $\ker P(t)$. The two linear coefficients each have rank at most $h$, as the variable $t$ occurs in only $h$ unary equations. The constant and linear coefficient maps are restrictions of rational matrices, so they commute with the field and are transported by every old-subspace-preserving conjugator. Apply (5) to both pencils. Taking the difference of their rational suprema defines $r_{\rm gen}(A)$ and proves (2) and convergence in (1). A separate application of (5) to each pencil would give $2h$ in (1). We prove the sharp bound $h$ next. The limit in (1) makes this independent of how the equations were chosen.

Graph inverses, products and sums are finite constructions, so rational functions may be used by expanding these operations. At a pole a swapped graph is a relation, even if it is no longer a map. The limiting statement is unchanged if the finitely many poles are omitted.

## 4. A sharp bound by mixing the two tests

Write $P^+(t)=(P(t),B)$, and denote by $d(a),d^+(a)$ the two nonnegative losses from the respective suprema $s,s^+$. In fact
$$
                  \sum_{a\in F}\max(d(a),d^+(a))\le r(P_1)        \tag{7}
$$
for all finite sets of distinct rational arguments.

Let $k=|F|$, and choose any subset $J\subseteq F$ of size $j$. To the coefficient map of Section 2 append the $j$ outputs $B x(a)$ for $a\in J$, where $x(t)$ is the input polynomial. Evaluating the original output at every point of $F$ and keeping these extra outputs gives rank
$$
              \sum_{a\in J}r(P^+(a))+\sum_{a\in F\setminus J}r(P(a)).
$$
The loss from evaluation is still at most $r(P_1)$, since the extra outputs are retained unchanged.

On the other hand, translate the variable to $t=b+z$ for any rational $b$, transforming the coefficients of $x(t)$ as well. The extra outputs now apply a $j\times k$ Vandermonde evaluation matrix to the list of $B$-images of these new coefficients. It has row rank $j$. Row reduce it with pivots chosen from **highest degree to lowest**. A pivot at degree $i$ reads $B$ of coefficient $i$ plus a combination of lower-degree images. When the first $i$ coefficients vanish, that readout is exactly $B$ of coefficient $i$. Use the filtration of (4), projecting at step $i$ onto row $i$ of the convolution and, at a pivot, that extra readout too. This bounds the rank from below by
$$
                       j\,r(P^+(b))+(k-j)\,r(P(b)).
$$
Let $b$ run through distinct rationals. Both ranks converge to their suprema by (5). Comparing bounds gives
$$
              \sum_{a\in J}d^+(a)+\sum_{a\in F\setminus J}d(a)
                           \le r(P_1).
$$
Take $J$ where $d^+(a)\ge d(a)$ to get (7). Since the absolute difference of two nonnegative numbers is bounded by their maximum, (6) now gives (1) with constant $h$. It is sharp. For the output space of $tI$ the rank drops from one to zero at $t=0$. Direct products of the images of $t-a_i$ give equality for $h$ occurrences, even with the losses at $h$ different points.

## 5. What this proves about the seven-reading shear

In the [original realization](../gaussian-shear-rank/README.md), $U$ is a scalar over $\mathbb Q(U)$ on the generated diagram, and every nonzero rational function is bijective with distinguished ambient graph. The integral change $v\mapsto v,\ f\mapsto3 f,\ r\mapsto r$ on **every** slot of **every** summand gives a rank-preserving invertible $L$. It is congruent to the identity modulo two, so it fixes the weighted cuts by the same narrow-strip estimate as the shear, and fixes the entire generated diagram by continuity. The one-slot identity gives $LUL^{-1}=U^3$. The successive $U^{3^i}$ are distinct by polynomial invertibility. They give (2). The same applies to any nonconstant $F(U)$ since the rational degrees of $F(t^{3^i})$ are strictly increasing.

**Maximal separation from observed operators.** Let $B$ be any map with graph in the old completed diagram, even a single-valued map on an old distinguished domain $X$. Test $\operatorname{graph} B\cap\operatorname{graph}(qI)$. For distinct rationals the eigenspaces are linearly independent. Indeed apply $B$ to a vanishing sum and subtract an eigenvalue times the sum, then induct. The images of eigenvectors stay in $X$, so the proof works on the indicated domain. The sum of their ranks is bounded by $r(X)$. Thus the generic intersection has rank zero. Strictness and (2) give
$$
       \operatorname{graph} B\cap\operatorname{graph}F(U)=0
         \qquad(F\notin\mathbb Q).
$$

For total $B$ this means $B-F(U)$ is bijective by rank-nullity, has normalized image rank one, and the two graphs have distance two, the maximum for graphs. The parameter $B$ can come from a rank limit. It need not itself preserve the cuts.

**No such scalar in every realization.** Apply [the constrained realization](RIGIDIFICATION.md#3-a-realization-constraining-arbitrary-operators). For each operator $T$ preserving the input cuts by inclusion, take one good interval. There it acts by a graph in the restricted diagram. Extend this graph by the zero map on the complementary total event. This gives a total graph in $D_2$ that agrees with $T$ on a nonzero vector. In the version with actual binary relabelings use the first diagonal component on a common good interval, and extend the corresponding distinguished label by zero off the interval. Agreement on a single nonzero vector is enough. In any faithful ranked extension naming the graph of that same $T$ on those vectors the intersection would have strictly positive rank. Consequently this realization admits no operator having the generic rank behavior (2), even for the one-graph intersection tests.

The obstruction can be witnessed using only **finite** old terms if one is testing a putative ranked extension. Approximate the total graph just found by a finite old term closer in rank than half the positive intersection rank. Intersection is nonexpanding both at the alleged scalar and at every rational specialization, so the finite test still contradicts (2). The approximating old term may be a binary relation instead of a graph.

## 6. What is intrinsic

Two extensions satisfying (2) have the same completed ranked diagram generated by $D$ and the one graph, with the indicated generator matched. For any two finite terms their distance is given by the ranks of the terms and their intersection. Equation (2) makes these equal in both extensions. The map on terms is therefore well defined after identification at distance zero, is isometric and respects the operations by construction. Its unique continuous extension gives the claimed isomorphism of completions.

Conversely, [the cyclic construction](EXTENSION.md) adds such a scalar to **any** realized mass-one rational ranked diagram, keeping all its original ranks. Thus the rule for the extension is intrinsic to the observation diagram. Existence of an implementing generic scalar on the particular original vectors is a separate property. There is no appeal to a uniqueness theorem for Gaussian realizations.

The field and lift calculations are written inputs. The [kernel replay](formal/README.md) verifies the orbit separation argument and the sharp projected-kernel estimate by a second method, given below. The finite-term reduction, identification of the Gaussian model, change-of-realization construction and matrix interpolation proof above are written arguments. No external peer review is asserted.

## 7. Direct proof by growing the kernel sum

This version explains the [Lean proof](formal/TetraStereo/Gaussian/ScalarPencil.lean). For the pencil $P_a=A-aJ$ on $X$, let $V$ be the kernel of the fixed output map $B$. Set
$$
 K_a(T)=T\cap\ker P_a,\qquad n_a(T)=r(K_a(T))
                 \qquad(T=V\text{ or }X).
$$
The rank of the reported solution set is $n_a(X)-n_a(V)$. For each of finitely many distinct parameters $a$ choose either $V$ or $X$ as $T_a$. Process all choices of $V$ first. Write $W$ for the sum of the preceding $K_c(T_c)$, and put $S=W+K_a(T_a)$. Then $S\subseteq T_a$. Since $P_a$ acts on each preceding kernel as $(c-a)J$ and $c\ne a$,
$$
                     P_a S=P_a W=JW,\qquad P_b S\subseteq JS
$$
for **any** comparison parameter $b$. The kernel of $P_a$ on $S$ is exactly $K_a(T_a)$. Two applications of rank-nullity give
$$
 n_a(T_a)-n_b(T_a)
 \ \le\ [r(S)-r(JW)]-[r(S)-r(JS)]
 \ =\ r(JS)-r(JW).
$$
The right side telescopes, giving the bound $r(J)$ on the sum. We may choose the comparison parameter separately for each of the two domains, or even separately at each step. Taking infima in the kernel ranks and then choosing the larger of the two nonnegative deviations at each point proves (7). An infimum need not be attained for this step.

On an infinite conjugate orbit the kernel dimensions at $U$ are minima. Otherwise a single lower comparison value and arbitrarily many equal-rank conjugates violate the same bound. Thus the absolute error from the actual rank at $U$, summed on any finite set of distinct rational parameters, is at most $r(J)\le h$. This proof needs neither a simultaneous complement for the old subspaces nor a finite-dimensional rational approximation.
