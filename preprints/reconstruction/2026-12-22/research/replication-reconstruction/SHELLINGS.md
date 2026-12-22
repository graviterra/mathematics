# Recognizing generalized convex shellings in fixed dimension

**Graviterra** · Independent composition

[Prior work audit](PRIORITY.md) · [Sharp separation cost](SEPARATION.md) · [Realization spaces](SHELLING-SPACES.md) · [Auxiliary point counts](AUXILIARY.md) · [Factorizations](FACTORIZATION.md) · [Planar order types](DEEP-TWO-SCORES.md) · [Signed pairs](DEEP-HIGHER-SCORES.md) · [Research guide](CONVEXITY.md)

This is a written consequence found while checking the earlier score results against the literature. It concerns an established representation problem. No word length, score alphabet or observation rule occurs in the statement.

## 1. Statement and comparison

Given distinct labelled points $p_x\in\mathbb R^d$ and a finite set $Q$ with $p_x\notin\operatorname{conv}Q$ for all $x$, the generalized convex shelling has closure
$$
 C(A)=\{x:p_x\in\operatorname{conv}(\{p_a:a\in A\}\cup Q)\}.
$$
It is separable when the convex hulls of the labelled points and $Q$ are disjoint. We call the points of $Q$ auxiliary. A stem at $x$ is a set $A$ minimal with $x\in C(A)\setminus A$. The input specifies all labels and the **complete list of stems with their roots**, so each implication is recorded as $(A,x)$. In particular, the input need not list all closed sets.

**Theorem.** For each fixed $d\ge2$, deciding realizability in $\mathbb R^d$ is $\exists\mathbb R$-complete for each of the following conventions.

1. Any finite $Q$, with the option of allowing $Q=\varnothing$.
2. Nonempty finite $Q$ with separability required.
3. Exactly one auxiliary point, with or without the separability requirement.

There is one reduction for each $d$ that works simultaneously for all conventions. Its yes instances admit a single auxiliary point strictly separated from all labels. Its no instances fail even with unrestricted $Q$. In the plane all singletons are closed and all stems have size two. For $d\ge3$ only one label can be generated, the two-element stems form a perfect matching on the other labels, and all remaining stems have size three.

Here $\exists\mathbb R$ is the class defined by polynomial-time reduction to feasibility of real polynomial equations and inequalities. In particular the statement concerns recognizing whether **some** set of coordinates works. Checking a supplied rational realization in fixed dimension is a different question.

[Kashiwabara, Nakamura and Okamoto](https://doi.org/10.1016/j.comgeo.2004.05.001) established existence in unrestricted dimension. [Okamoto, chapters 2–3](https://people.inf.ethz.ch/emo/DoctThesisFiles/okamoto05.pdf#page=95) discusses minimizing dimension and the separable planar case. [Hoffmann and Merckx, Theorem 12](https://arxiv.org/pdf/1801.05992#page=16) concern ordinary point convexity with $Q$ fixed to be empty. A negative instance for ordinary point convexity can become positive on allowing auxiliary points. The distinction is visible in the reductions below. We use the classical hardness of simple planar order-type realizability, [Schaefer, Cardinal and Miltzow, CG1](https://arxiv.org/pdf/2407.18006#page=51). That survey distinguishes ordinary point realizability in [CG7](https://arxiv.org/pdf/2407.18006#page=52).

## 2. Membership in the existential theory of the reals

For unrestricted $Q$ one point per listed implication suffices, with one spare point if nonemptiness is required. In an existing realization, take a convex certificate for each implication. Group its auxiliary terms into one point of $\operatorname{conv}Q$ whenever their weight is positive. The new auxiliary hull lies inside the old one, so it preserves every nonmembership, and the certificates preserve every membership. Strict separability persists. The one-point convention just uses one variable point.

Carathéodory's theorem bounds the number of labelled premises of a minimal implication by $d+1$. Reject longer minimal stems. For each $x$ and each $A$ omitting $x$ with $|A|\le d+1$, demand membership exactly when $A$ contains a listed stem at $x$. Use convex combination variables for membership and a strict separating affine functional for nonmembership. Enforce distinct labels, and disjoint convex hulls by strict separation when requested. The case $A=\varnothing$ enforces exclusion of every label from the auxiliary hull. An empty hull imposes no comparisons. There are polynomially many constraints at fixed $d$. Larger subsets follow by Carathéodory. If the input is not promised valid, also reject repetitions within a stem, stems containing the root, empty stems, or strictly nested stems at the same root, and ignore duplicate records. Equality with a geometric closure enforces the remaining axioms.

## 3. The plane and an auxiliary point lemma in every dimension

### When a minimal implication holds at every auxiliary point

**Lemma.** In a generalized convex shelling in $\mathbb R^d$ with $K=\operatorname{conv}Q$ nonempty, every stem $A$ at $x$ has size at most $d$. If $|A|=d$, then
$$
       p_x\in\operatorname{conv}\big(\{p_a:a\in A\}\cup\{q\}\big)
                  \qquad\text{for every }q\in K. \tag{1}
$$
In particular if every stem has size $d$, replacing all of $Q$ by any one point of its convex hull preserves the geometry.

**A stronger certificate.** For any prescribed $q\in K$ one can use $q$ and at most $d-|A|$ further auxiliary points for this stem. Follow the ray from $q$ through $p_x$ to its last point $y$ in the compact polytope $P=\operatorname{conv}(\{p_a:a\in A\}\cup Q)$. The ray is defined since $p_x\notin K$. The point $y$ is on a proper relative face of $P$, so is a combination of at most $d$ of its vertices. As $p_x\in[q,y]$, every labelled premise must occur among those vertices by minimality. This proves the bound and (1), even if the labelled points span a lower-dimensional space. Keeping one common $q$ and the further points used for each stem gives a simultaneous bound $1+\sum_{(A,x)}(d-|A|)$ within the original dimension. Shrinking the auxiliary hull cannot introduce any new implications. ∎

**A second proof of (1).** Fix $q_0\in K$ and normalize directions $u$ by $u\cdot(p_x-q_0)=1$. Strict separation of $p_x$ from $K$ defines a nonempty convex domain there. For each $a\in A$, intersect the domain with $u\cdot(p_x-p_a)>0$. The resulting convex sets have empty total intersection by the implication. Every proper subfamily intersects by minimality. Helly's theorem in dimension $d-1$ gives $|A|\le d$.

Suppose $|A|=d$. If $p_x\in\operatorname{conv}\{p_a:a\in A\}$ there is nothing to prove. Otherwise the set of $q\in K$ satisfying (1) is nonempty by grouping the auxiliary terms of a certificate. It is relatively closed by compactness of the coefficient simplex. For each such $q$ all $d+1$ coefficients are positive, by minimality and the assumption just made. The $d+1$ points are affinely independent, since otherwise one could move the coefficients along an affine dependence until one vanishes. Therefore their barycentric coordinates depend continuously on $q$ in a neighborhood of that point, and stay positive locally. The set is relatively open as well. Connectedness of $K$ proves (1). Shrinking $K$ cannot create a new membership, so preserving all stems suffices. ∎

[Hachimori, Proposition 2.1 and Corollary 2.2](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1349-15.pdf#page=8) already proves the size bound at each specified root, including the $d+1$ bound for empty $Q$. The common-point conclusion is an elementary refinement of the underlying geometry. [His Theorem 2.3](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1349-15.pdf#page=9) also determines the possible planar pair graphs at one root. The planar reduction below uses all roots together.

In the plane, closed singletons leave only stems of size two. Consequently **any one** $q\in K$ preserves the entire closure. If a pair $a,c$ generates the whole set and there is at least one other label, the point $q$ is separated from all labels. Indeed $q$ cannot lie on the segment $[p_a,p_c]$. Otherwise (1) would put each other label on one of the two subsegments cut by $q$, contradicting closed singletons. Choose a linear height strictly larger at both endpoints than at $q$. All other labels lie in the triangle with $q$ by (1) and have strictly larger height than $q$ as well.

### Converting one separated point to two scores

Translate the auxiliary point to zero and write the other points as $(a_i,b_i)$ with $b_i>0$. Put
$$
 x_i=a_i/b_i,\qquad y_i=-1/b_i.
$$
The $x_i$ are distinct, since equal rays would give a singleton implication. A convex certificate using the origin is exactly a probability vector $(\lambda_i)_{i\in A}$ satisfying
$$
                   x_j=\sum_{i\in A}\lambda_i x_i,
             \qquad y_j\le\sum_{i\in A}\lambda_i y_i. \tag{2}
$$
Indeed $p_j=\sum \alpha_i p_i$ with $\alpha_i\ge0,\ \sum\alpha_i\le1$ corresponds to $\lambda_i=\alpha_i b_i/b_j$. Shear $y_i$ to $y_i-Mx_i$ so the ordinates decrease strictly as the abscissae increase. This preserves (2). In (2) we can now relax the abscissa equality to $x_j\le\sum\lambda_i x_i$. If the mean abscissa is too large, some selected point has abscissa at most $x_j$, since otherwise all ordinates are too low. Mixing toward that point to achieve equality maintains the ordinate bound. This is precisely the downward convex hull of two scores.

Conversely, start with any two-score realization having closed singletons. Its coordinates are strictly oppositely ordered. Translate the second coordinates to be negative and reverse the substitution, using $b_i=-1/y_i$ and $a_i=b_i x_i$. The same argument gives a shelling with one separated auxiliary point. This works for all subsets.

### Reduction

Use the [planar reduction, Section 2](DEEP-TWO-SCORES.md#2-recognition-via-planar-order-types). Choose an extreme candidate $0$ in a uniform triple-sign table $\chi$ and an order $1,\ldots,m$ with $\chi(0,i,j)=+$ for $i<j$. Try each candidate and check transitivity of the tournament at it. A realizable input always permits such an order. On increasing triples $i<j<k$ prescribe $j\in C(\{i,k\})$ exactly for positive signs, with no other additions besides those from contained pairs. In particular $\{0,m\}$ generates everything.

The cited reduction proves equivalence with two-score realizability. Its forward projective change puts the points in increasing first-coordinate order, then a shear gives decreasing second coordinates. In reverse, the rules from pairs containing $0$ force that order up to reversal. The determinant on an increasing triple is nonnegative for a prescribed addition and strictly negative otherwise. Adding a sufficiently small positive multiple of the squared first coordinate to the second makes every tolerated zero positive.

The forward construction and (2) give one separated point. In reverse, any nonempty $Q$ reduces to two scores by (1) and (2). If $Q=\varnothing$, the pair $\{0,m\}$ generating all labels forces collinearity. The rules $i\in C(\{0,j\})$ force the prescribed order along the segment, up to reversal. All increasing triples must therefore be positive in the input, which is realizable on a parabola.

Invalid orders or invalid pair closures can be sent to the fixed no instance of three free leaves where any two generate a center. Validity of the pair closure can be checked on at most four initial labels for idempotence and two for anti-exchange, as in the cited reduction. Without auxiliary points, the center cannot lie between every pair. With nonempty $Q$, normalize the directions at the center as above. Each leaf cuts out a nonempty initial segment, final segment or the whole interval where the center wins against it. Three such sets cannot be pairwise disjoint.

## 4. Dimensions three and higher

### The signed rules

Start with a uniform planar order-type instance on $m\ge3$ labels. In a realization let $b_i=(x_i,y_i,1)$ be its homogeneous columns, padded with zeros in $\mathbb R^d$. Add $d-3$ more columns, the last $d-3$ coordinate vectors, called anchors. In the first three coordinates let
$$
 L=b_1+\epsilon b_2+\epsilon^2 b_3
$$
for sufficiently small $\epsilon>0$. It lies outside the span of every two point columns. For each triple of point indices, expand $L=\alpha_i b_i+\alpha_j b_j+\alpha_k b_k$. The nonzero signs of the coefficients are determined by the input alone. For example
$$
 \operatorname{sgn}\alpha_i=
 \operatorname{sgn}([L b_j b_k])/\chi(i,j,k),
$$
where the numerator is the first nonzero sign of $\chi(1,j,k),\chi(2,j,k),\chi(3,j,k)$, with repetitions interpreted as zero. These instructions work on sign tables before any realization is known.

Introduce a root $z$ and two labels $(i,+),(i,-)$ for every point or anchor index. Only $z$ can be generated. Each matched pair generates $z$. On each triple of point indices the unique signed triple that generates $z$ has signs opposite the three coefficients. These rules define a convex geometry for **any** input since only one omitted label can enter. The construction has polynomial size.

If an all-positive triple would be forbidden as a strict win, reject the input. Indeed a positive functional on all point columns has positive value on $L$, excluding an expansion with all negative coefficients. Use as a fixed no instance $d+1$ matched pairs and no triple rules. In a realization a strict root comparison against every selection of one sign per pair realizes all $2^{d+1}$ strict sign patterns on $d+1$ difference vectors in $\mathbb R^d$, as shown below. That is impossible by linear dependence.

### One separated auxiliary point suffices in the forward direction

Set $p_z=0$ and
$$
 p_{i,\sigma}=-\sigma b_i/\|b_i\|,\qquad
 q=-(1+\eta)L/\|L\|,\qquad Q=\{q\}.
$$
All leaf points on the unit sphere are distinct, and none points along $q$. Choose $\eta>0$ small enough that $p_{i,\sigma}\cdot q<1$ for every leaf. Each leaf uniquely maximizes its own linear functional against every other point, and $q$ lies strictly outside the unit ball. This gives separability and keeps all leaves free.

The root can be strictly separated from $Q$ and a set of leaves precisely when there is a vector $w$ with
$$
             L\cdot w=1,\qquad \sigma b_i\cdot w>0
                    \quad\text{for each selected leaf}. \tag{3}
$$
A matched pair makes this impossible. Otherwise anchor signs are unrestricted in their own coordinates. The first three coordinates vary in an affine plane. Any signed pair on distinct point indices is feasible there. On a triple the three evaluations are subject only to their $\alpha$-weighted sum being one. Exactly the prescribed triple is impossible. Helly's theorem in the plane deals with all larger sets. This proves that the entire closure is correct.

### Arbitrary auxiliary points cannot evade the reverse direction

If $Q$ were empty, the root would lie between the members of every matched pair. Reversing all signs in a triple then replaces its three vectors from the root by negative multiples. A convex dependence through the root persists under that operation, contradicting the unique forbidden signing on a triple. Thus $Q\ne\varnothing$.

Choose **any** $q\in Q$. For an arbitrary alleged realization put
$$
 e=p_z-q,\qquad h_i=p_{i,-}-p_{i,+}.
$$
Whenever a signed set fails to generate the root, a strict separator $w$ gives
$$
                   e\cdot w>0,\qquad \sigma h_i\cdot w>0. \tag{4}
$$
Indeed a beaten leaf's mate must score at least as high as the root since the pair and $Q$ generate it. This sign argument also works without $e$ for the fixed no instance with empty $Q$. The point of (4) is that the halfspace $e\cdot w>0$ is common to all the comparisons. No restrictions on any other auxiliary point are used.

Write $F$ for the ordered anchor difference vectors. For every point triple the columns $(h_i,h_j,h_k,F)$ form a basis. The seven allowed signings with all choices on the anchors, together with negatives of the witnesses for this independence argument, give every orthant. A nonzero dependence precludes the orthant matching its nonzero coefficients. Expand $e$ in this basis. Every sign choice opposite all its nonzero coefficients is impossible under (4), so none of the first three coefficients vanishes and their signs are the prescribed $\alpha$ signs.

Set $B_{ijk}=\det(h_i,h_j,h_k,F)$. Cramer's rule gives
$$
 \frac{\operatorname{sgn}\det(e,h_j,h_k,F)}{\operatorname{sgn}B_{ijk}}
 =\frac{\operatorname{sgn}([L b_j b_k])}{\chi(i,j,k)}
$$
where the numerator on the right means the formal sign from the input. Thus the sign ratio between $B_{ijk}$ and $\chi(i,j,k)$ agrees on all triples sharing a pair. By connectivity it is constant. Modulo the span of $F$ the columns give the prescribed rank-three signs up to global reversal.

Finally the all-positive point selection with every possible anchor signing is allowed. The vector of anchor evaluations of the witnesses meets every open orthant. Their convex hull contains zero, since a strictly separating functional would fail in the opposite orthant. A convex combination gives a common functional annihilating the anchors and positive on every point column $h_i$. With no anchors take the witness itself. Scaling onto its level-one plane gives the required planar realization, reversing orientation if necessary. This finishes the proof. ∎

## 5. What follows and what does not

* The hardness survives a gap between **one separated auxiliary point** and **no representation with any number of auxiliary points** in the given dimension. In particular, computing the least dimension in the sense of generalized convex shellings has this decision problem as a special case.
* For a planar geometry with closed singletons and a nonempty auxiliary set, one point of its auxiliary hull suffices. In the separable case this identifies the entire class with two-score geometries having closed singletons.
* For $d\ge3$, the forward argument also works for deciding realizability of a **single stem clutter** at a distinguished root, with matching pairs and signed triples. The reverse needed no exposure of the other leaves. Membership simply drops the leaf constraints, retaining distinctness and auxiliary exclusion.
* The input size matters. Listing every closed set can be exponentially more expensive than listing stems. No hardness under that expanded encoding is inferred here. The proof also makes no claim to settle recognition for every other representation of convex geometries.

The score reductions and the shelling extension are written proofs. The [kernel replay](lean/README.md) covers separate results.
