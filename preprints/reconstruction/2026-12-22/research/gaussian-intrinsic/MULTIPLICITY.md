# Classification of complete realizations and their invisible fields

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $A$ be the algebra of distinguished operators of the completed seven-reading diagram $D$. A complete realization here is faithful, takes all meets to literal intersections and is complete for the metric given by the rank of the least distinguished support of a difference. Write $E_D(V)$ for endomorphisms preserving all completed labels on tuples. By [the module theorem](MODULES.md), these are the left $A$-linear endomorphisms. An isomorphism matches the interpretation of each label. We do not prescribe a choice of maps implementing relabelings.

For a positive chamber event $z$, viewed as a central projection, write $\operatorname{dens}(zV)$ for the least size of a dense set in the support metric. Normalize the metric on a part by its mass if desired. Write $X$ for the ordered chamber with its probability measure.

**Field theorem.** For a field $K$ of characteristic zero and any complete realization $V$,
$$
 \boxed{\qquad
  K\hookrightarrow E_D(V)\quad\Longleftrightarrow\quad
       \operatorname{dens}(zV)\ge |K|\quad
                   \text{for every } z \text{ of positive measure}.
       \qquad}                                                     \tag{1}
$$
The embeddings are unital. In particular every countable such field acts. When $|V|\le\mathfrak c$, any one field of cardinality $\mathfrak c$, including $\mathbb Q_2$, acts exactly when $V$ is isomorphic on all completed labels to the original Gaussian function realization. It then carries that entire original ranked extension by transport.

Here is the full classification behind (1).

* The chamber has an intrinsic countable measurable partition, modulo null sets, by infinite cardinals $\kappa$. On the part of type $\kappa$ every nonzero central restriction has density $\kappa$.
* On each uncountable part $z$ the model is uniquely specified by that cardinal, as $\widehat{(Az)^{(\kappa)}}$.
* On the separable part the remaining invariant is a measurable function $m(x)\in(0,\infty]$ defined almost everywhere. It is the sum of the local ranks in any countable cyclic decomposition. Two such models are isomorphic precisely for equal functions almost everywhere.

## 1. Homogeneous parts

Every positive central restriction is infinite by faithfulness and rational scalar multiplication. Thus its density is infinite. Inside any positive event choose a positive subevent of **least** density among all its positive subevents. This uses the well-ordering of cardinals. A smaller positive subevent is its continuous projected image, so cannot have greater density, and minimality prevents smaller density. Take a maximal disjoint family of these homogeneous events. It is countable by their positive measures and covers almost everywhere. A countable union of disjoint events of the same type is still homogeneous of that type. For the upper bound, finite pastings of dense sets are dense since the remaining central mass tends to zero. For the lower bound project onto any positive intersection. Distinct types cannot overlap on a positive event, proving uniqueness after merging equal types. Complete models are determined by their parts since arbitrary central pastings are possible by convergence of finite partial sums.

Use the decompositions of [the module theorem](MODULES.md#3-cyclic-coordinates-and-arbitrary-prescribed-independent-families)
$$
               V\simeq\widehat{\bigoplus}_{i\in I} Ae_i,
             \qquad d_i(x)=r_x(e_i)
$$
with nonzero idempotents $e_i$. The local rank $r_x$ and comparison by rank profiles are from [the complement theorem](COMPLEMENTS.md#5-passing-to-the-whole-chamber). Each summand is separable because $D_2$ is. In every positive event $z$ one has
$$
        \operatorname{dens}(zV)
                 =\max\big(\aleph_0,\,|\{i:ze_i\ne0\}|\big).       \tag{2}
$$
Finite sums of dense sets prove the upper bound. For a positive integer $n$ the generators $ze_i$ of ranks at least $1/n$ in different summands are $1/n$-separated by the row-rank formula. Take the countable union of these lists for the reverse inequality.

## 2. The separable part

Restrict to this part and use its unit for the notation below. The list of summands is countable by (2). Put
$$
                            m(x)=\sum_i d_i(x).
$$
Vanishing on a set of positive measure would contradict faithfulness. This function is the essential supremum of the local ranks of supports of **all finite tuples**. Indeed the tuple consisting of any finite list of the generators in their separate summands has support the product of their images. To see this, any old matrix annihilating that tuple kills those images separately. Projections off the support give the assertion. These tuples already exhaust the claimed sum. Conversely any tuple supported on finitely many summands is an old matrix image of such a tuple and has local rank at most that sum. Approximate a general tuple by finite ones and use
$$
    \rho(\sigma(v),\sigma(w))\le 2r(\sigma(v-w)),
$$
which follows from the two support inclusions for a sum. A subsequence of the local ranks converges almost everywhere. This proves the assertion and invariance of $m$.

For sufficiency, align two countable lists with the same sum by using adjacent half-open intervals of lengths $d_i(x)$ and $d'_j(x)$ starting at zero. Let $h_{ij}(x)$ be the length of the overlap. These measurable functions sum along each row and column to the corresponding ranks. Split the two systems of projections with these profiles. Explicitly, inside each summand take the required pieces successively with distinguished complementary remainders. The remaining ranks tend to zero by integration. Thus the orthogonal idempotents in one row sum to its initial idempotent in rank. The algebraic sum of their left ideals is dense in the corresponding left ideal by right multiplication by partial sums.

The paired pieces are isomorphic by equal profiles. Indeed an isomorphism of distinguished images gives mutually inverse maps of the left ideals by precomposition on those images. These identifications give an $A$-linear isomorphism on dense direct sums, isometric by the module norm, so extend to the desired isomorphism. This also works when one or both lists are finite. Conversely every measurable $m$ in the stated range occurs, by taking the successive lengths in the unit intervals of $[0,m(x))$ and realizing the resulting projections. Positivity almost everywhere ensures faithfulness. In detail, for any nonzero operator $a$, on some positive event both its image rank and some $d_i$ are bounded away from zero. A nonzero piece of $\operatorname{im} e_i$ there embeds into a complement to $\ker a$ by local comparison. The embedding extends by zero, giving a member of $Ae_i$ on which left multiplication by $a$ is nonzero.

## 3. Uncountable multiplicity

Work on one homogeneous part of uncountable density $\kappa$ with its own unit. By (2) the index set has size $\kappa$, and on every positive central event there are $\kappa$ indices of positive rank somewhere on it, meaning positive integral over it. This remains true after fewer than $\kappa$ indices have been used.

Among the unused indices there is a countable list whose rank sum is at least one almost everywhere. To see this, take the essential supremum of all finite sums truncated at one. It is attained as the limit along a sequence of increasing finite sets, by maximizing the integral and taking unions. If on some positive event the limit were bounded below one by a fixed amount, every unused index outside this countable list would vanish there, by adjoining it to the increasing sets. This contradicts (2). The assertion follows.

The corresponding countable block contains a free cyclic summand. Truncate its cumulative profiles at one and split off pieces with those profiles. Their completed sum is isomorphic to the regular module by Section 2 applied to total profile one. Repeat this choice for all ordinals below $\kappa$. At each step fewer than $\kappa$ indices have been used, since the cardinality of a union of $|\alpha|$ countable sets is at most $\max(\aleph_0,|\alpha|)$ for an infinite ordinal $\alpha<\kappa$. No regularity assumption on the cardinal is needed. The disjoint blocks give $\kappa$ independent free cyclic submodules. By [absorption](MODULES.md#3-cyclic-coordinates-and-arbitrary-prescribed-independent-families) the realization is the completed free module on $\kappa$ generators. Its density on every positive part is indeed $\kappa$ by (2).

## 4. The field criterion

Any two different field elements have invertible difference. Since every $A$-linear bijection and its inverse preserve the module metric, evaluating all elements at a single nonzero vector of $zV$ gives a set separated by the positive norm of that vector. This proves necessity in (1).

For a countable field use [the rational matrix action](MODULES.md#6-universal-actions-by-the-matrix-rank-completion) on each cyclic summand. If $K$ is uncountable, the hypothesis rules out the separable part. On each remaining part the free multiplicity $\kappa$ is at least $|K|$. A rational space of dimension $\kappa$ admits the field by taking a direct sum of $\kappa$ copies of $K$ over itself. In the same basis act by these rational, column-finite matrices on the free $A$-module. All maps are $A$-linear and contractive and hence extend to its completion, retaining the field identities. Paste the actions over the homogeneous central parts. This proves (1).

At cardinality at most continuum, (1) for $|K|=\mathfrak c$ forces homogeneous density $\mathfrak c$ everywhere. The original model has this property since $\mathbb Q_2$ acts on it preserving every old label, and it has cardinality continuum. Thus the claimed equivalence to the original follows directly from Section 3. The [generic graph theorem](MAXIMAL.md) gives a separate test using one additional operator and its mixed ranks with old labels.

**Difference between scalar questions.** In (1) the field may consist of external operators. Requiring their individual graphs to belong to $D$ imposes the [coefficient field condition](DEPTH.md). Requiring only the uncompleted score cuts to be preserved gives the different result in [the bare-cut comparison](CUTS.md).
