# When the actual score cuts are linearly isomorphic

**Graviterra · Gaussian flags and reconstruction · Written proof**

There are two senses in which a linear map can respect the observations. Write $D$ for the completed generated diagram and $D_{\rm fin}$ for the input cuts and all their finite rational constructions in every arity. A map carrying each cut into itself automatically respects $D_{\rm fin}$. Its behavior on $D$ can require an extra assumption.

**Theorem.** Let two faithful realizations of $D$ have cardinality at most continuum. Suppose in both realizations

1. every tuple has a least distinguished label containing it, called its support,
2. every countable family of cosets of distinguished subspaces in a fixed finite arity with the finite intersection property has a common point.

Then there is a rational linear isomorphism carrying each individual score cut to its counterpart, hence carrying every $D_{\rm fin}$ label to its counterpart. The isomorphism is not required to match the interpretations of $D\setminus D_{\rm fin}$ or the implementing group maps.

The hypotheses hold for [the original model and another realization](COMPLETE.md) which bounds the size of division rings preserving all completed labels. Thus under these hypotheses **every** model has the same external symmetries of the actual cuts up to conjugacy, including a transported copy of the original shear field and conjugator. They need not preserve the interpretations of completed labels. In particular one cannot infer a common ranked expansion by those operator graphs.

By [complementation](COMPLEMENTS.md) and the [coset lemma](COMPLETE.md#1-two-forms-of-completeness), the two hypotheses hold in every faithful vector-complete realization with literal meets. The extra coset hypothesis is not among the [rank axioms](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=4). Below is a direct proof using only those two vector hypotheses and the splitting of the Gaussian total.

## 1. Two ingredients

First, [the total factorization](TOTAL.md) writes $D_a$ as $L^0(\nu;D^\circ_a)$ for the centered diagram $D^\circ$ and Gaussian law $\nu$ of the total $H$. Each $P\in D_{\rm fin}$ admits a version $h\mapsto P(h)$ continuous in rank distance off a **finite** set. This holds separately for each primitive by the cut formula. A nonzero centered score has a continuous Gaussian distribution and a pure total cut has just one possible jump. Rational operations are continuous, giving the assertion.

Second, the countable coset condition and supports imply the same condition for arbitrary families. For a family having the finite intersection property, take the infimum $m$ of the ranks of the directions of finite intersections. Choose nested finite intersections $x_n+P_n$ with direction ranks tending to $m$, and let $x$ lie in all these cosets. For any original coset $y+Q$, its intersection with $x_n+P_n$ is nonempty. Hence $x-y\in P_n+Q$ for all $n$, with
$$
           r(P_n+Q)-r(Q)=r(P_n)-r(P_n\cap Q)\le r(P_n)-m .
$$
The support of $x-y$ is contained in every $P_n+Q$. By strict rank its sum with $Q$ equals $Q$. This proves $x-y\in Q$.

In particular a countable partition by measurable total events allows arbitrary pasting of vectors in their respective summands. Prescribe the desired components by cosets of the complementary summands and use the countable condition. They determine the vector uniquely since its support detects the intersection of the complements. Pasting vectors in a prescribed label keeps the result in that label by adding this condition to the family. Projections commute with taking supports in the sense that the projected support is the support of the projected tuple. This follows by testing the image and preimage of labels under the distinguished projection.

## 2. Many vectors with independent behavior on finite constructions

We prove a useful statement for **every** completed unary label $K$ of positive rank in either realization. There exist continuum many vectors $v_\alpha\in K$ such that for every finite list of distinct indices and every $P\in (D_{\rm fin})_s$,
$$
   (v_{\alpha_1},\ldots,v_{\alpha_s})\in P
                   \quad\Longrightarrow\quad K^s\subseteq P.      \tag{1}
$$
The conclusion concerns all finite constructions simultaneously, including cuts at arbitrary real thresholds.

Choose countably many vectors $x_n\in K$ whose supports $B_n$ have join $K$. The join over all vectors is $K$ by faithfulness. Take finite subjoins whose ranks tend to the supremal rank and use rank continuity. By Lusin's theorem, for each $n$ choose countably many compact sets covering almost every $h$ on each of which the measurable map $h\mapsto B_n(h)$ is continuous. For completeness one can first approximate by finite-valued functions uniformly off sets of arbitrarily small measure, and then take compact subsets of their level sets with summable measure loss. On the intersection of the retained sets the uniform limit is continuous.

Form a countable list of all positive-measure intersections of these compact sets with open rational intervals. If $B_n$ in any one coordinate is not contained in a specified finite-construction label $P$, the deficit function
$$
       h\longmapsto r(B_n(h))-r(\iota B_n(h)\cap P(h))
$$
is positive on a set of positive measure, where $\iota$ inserts the indicated coordinate and zero elsewhere. Choose one of the compact sets with positive-measure failure, remove the finitely many possible discontinuities of $P$, and use relative continuity. Some set on the countable list has strictly positive deficit **everywhere**. The list is independent of $P$, the arity and the coordinate.

There is a countable measurable partition whose every cell meets every listed set in positive measure. To obtain it, on the complete metric space of measurable sets modulo null sets with distance of symmetric difference, for each listed $E$ the condition
$$
                0<\nu(B\cap E)<\nu(E)
$$
is open and dense. Density follows by altering an arbitrarily small positive part, using nonatomicity. The space is complete by taking a subsequence of summable successive distances and its almost everywhere limit. Baire gives a simultaneous split. Repeat on the remaining part and assign any leftover to the first cell.

Index the cells by all pairs $(k,f)$, where $k\ge1$ and $f$ maps $k$-bit strings to nonnegative integers. This set of pairs is countable. Put $x_0=0$, indexing the chosen vectors from one. Index the $v_\alpha$ by infinite binary strings. On the cell $(k,f)$ assign to $v_\alpha$ the restriction of $x_{f(\alpha|_k)}$ there, using the first $k$ bits. Pasting is allowed by Section 1.

Given distinct indices, take $k$ distinguishing them. Each coordinate can be assigned any $x_n$ with the others zero by choosing $f$. If their tuple belongs to $P$, applying the corresponding cell projection puts the restriction of $\iota B_n$ in $P$ on that cell. Any positive-measure failure of the full inclusion would contain a listed set by the preceding argument, contradicting the choice of the partition. Thus $\iota B_n\subseteq P$ for every coordinate and $n$. Taking joins gives (1).

## 3. Extending a partial isomorphism by one vector

Take a rational linear isomorphism between two subspaces of cardinality less than continuum, preserving and reflecting membership in each label of $D_{\rm fin}$ on all finite tuples there. Pick a new vector $y$ in the source. Impose in the target all conditions
$$
                 (x',z)\in P,\qquad P\in D_{\rm fin},
$$
where $x'$ is the mate of a finite tuple $x$ from the source subspace with $(x,y)\in P$. Repetitions, linear combinations and arbitrary coordinate order are covered by rational preimages. Any finite list of conditions is solvable in the target. The projection describing solvability is itself a finite construction on the parameter tuple, so is preserved by the partial isomorphism.

These conditions on $z$ are cosets. Take a simultaneous solution $z_0$ by Section 1. The full set of solutions is $z_0+K$ where $K$ is the meet in $D$ of their vertical directions, by the support hypothesis. The same direction applies in the source.

Consider a negative condition $(x,y)\notin P$ and write $P_v=\{u:(0,u)\in P\}$. If $K\subseteq P_v$, **no** simultaneous solution in the target can belong to $P$ with $x'$. Otherwise all the positive conditions together with this extra membership would be finitely solvable in the source by reflection of projections. They would therefore have a simultaneous solution there. It differs from $y$ by an element of $K$, forcing $(x,y)\in P$.

If $K$ is zero, this already settles every negative condition. Otherwise take the family from (1) for $K$ in the target. Use as candidates $z_0+v_\alpha$. For any fixed tuple $x$ of length $p$ only **countably** many indices violate any of its negative conditions. To prove it, choose finitely many distinct offending indices $\alpha_j$, $1\le j\le s$, and a violated relation $P_j$ for each. Their deficits
$$
               \delta_j=r(K)-r(K\cap (P_j)_v)
$$
are strictly positive by the previous paragraph.

Make a single finite construction, in variables $u_1,\ldots,u_s$, saying that there exist $a$ of arity $p$ and $b$ of arity one such that
$$
                     (a,b+u_j)\in P_j\qquad (1\le j\le s).
$$
It contains the tuple of $v_{\alpha_j}$ by taking $a=x'$ and $b=z_0$. By (1) its projection contains $K^s$. Intersect the **unprojected** system with $u_j\in K$. Its projection to the $u_j$ is now $K^s$ and its kernel over the parameter coordinates $(a,b)$ has rank $\sum_j r(K\cap(P_j)_v)$. Rank-nullity in the two directions gives
$$
              s\,r(K)\le p+1+\sum_j r(K\cap(P_j)_v),
              \qquad \sum_j\delta_j\le p+1.                    \tag{2}
$$
It follows that the set of indices violating a condition of deficit at least $1/m$ has size at most $m(p+1)$ for every positive integer $m$. This proves countability without counting the possible real thresholds.

There are fewer than continuum many finite tuples of old parameters, and a countable union per tuple still excludes fewer than continuum many indices. Choose any remaining index. All required memberships and nonmemberships now match, including linear dependence tests. Thus the correspondence extends to the spans with the new vector. Interchanging the models gives the reverse step. Enumerate both spaces in length at most the initial ordinal of the continuum, alternate the two steps and take unions at limit ordinals. Every proper intermediate span has cardinality less than continuum. This gives the stated rational linear isomorphism.

## 4. What this says about continuity

If a cut isomorphism also carries the interpretations of all completed labels to their counterparts, conjugation identifies the two rings preserving those labels. This is impossible for the two examples in [the complete-model comparison](COMPLETE.md). An isomorphism on actual cuts can therefore lose information about the placement of rank limits on vectors. The distinction already arises for the same rational space after transporting one realization along the isomorphism. The abstract completed rank diagram itself is uniquely determined by the finite diagram in both cases.

This argument uses the completion of the **label** metrics, literal intersections and the stated coset hypothesis. Literal meets and complete label spaces alone do not suffice, as shown by the [incomplete realization](RIGIDIFICATION.md). The [endomorphism theorem](BICOMMUTANT.md) identifies which cut-preserving maps also preserve the completed labels.
