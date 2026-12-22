# Exactly which fields act invisibly in every realization?

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $D$ be the completed seven-reading diagram, $A$ its algebra of total graph labels, and $C=C(D)=Z(A)=L^0(X,\mu;B)$ the [recovered coefficient ring](DEPTH.md). The coefficient field $B\subset\mathbb Q_2$ is countable. Denote by $E_{\rm cut}(V)$ the rational endomorphisms carrying each raw cut into itself and by $E_D(V)$ the endomorphisms carrying all old predicates into themselves diagonally. Actions are unital.

**Theorem.** For an **arbitrary** characteristic-zero field $K$ the following are equivalent.

1. Every faithful realization admits $K$ in $E_{\rm cut}$.
2. Every faithful realization admits $K$ in $E_D$.
3. $K$ embeds in $B$.

The same answer holds when requiring literal intersections of the ranked labels, rational Hamel dimension continuum, and genuine implementing maps for the binary group. It also holds if all three are imposed together. This statement does not require the vectors to be complete. With vector completeness the answer for $E_D$ changes to **all countable characteristic-zero fields** by [the module theorem](MODULES.md). For example $\mathbb Q(\sqrt{-1})$ works on every complete model, whereas $-1$ is not a square in $\mathbb Q_2$ by reduction of a putative unit square modulo four.

More strongly, there exists a single realization $Y$, before adding the optional relabelings, with a unital ring retraction
$$
               E_{\rm cut}(Y)\longrightarrow C
                    \quad\text{fixing every element of } C.         \tag{1}
$$
This strengthens the finite-generator result of [the interval construction](RIGIDIFICATION.md). There the common good interval was chosen separately for each finite list. Here multiplication survives without making any such simultaneous choice.

## 1. Coordinates and tests

Let $I=[0,1]$ be the set of coordinate indices, with its usual compact topology. This indexing has no relation to the scores. Use the rank-complete algebra $A$ as a left module over itself. The [module description](MODULES.md#2-the-metric-and-the-exact-representation-theorem) realizes the old predicates on **any** faithful separated left $A$-module, including intermediate submodules
$$
                  A^{(I)}\subset Y\subset A^I.
$$
Each predicate is the image of a matrix idempotent acting on tuple entries, hence evaluated coordinatewise. A vector with some nonzero coordinate has support size at least the rank of that coordinate. Thus there is separation and all meets are literal. The finite vectors already give faithfulness. We construct $Y$ inside the completion of the direct sum, so every vector uses at most countably many coordinates. Write $e_i x$ for a vector with the single coordinate $x\in A$ at $i$.

Use the probability coordinate $h=\nu((-\infty,H])$ of the total score, with Lebesgue law on $(0,1)$. For an interval $J$ there let $z_J$ be its central projection. Its image and kernel are finite constructions from the raw cuts using both signs. Hence **every** $T\in E_{\rm cut}(Y)$ commutes with $z_J$ regardless of continuity.

For $r=1,2$ use rows $u=(u_1,\ldots,u_r)\in A^r$ and the cyclic submodule $Au$. A row $v\notin Au$ has a defect visible on a positive-measure set of total scores. In fact choose a column $s$ with $usu=u$, using [the generalized inverse](MODULES.md#1-distinguished-matrices-and-left-ideals). Then
$$
             v\in Au\quad\Longleftrightarrow\quad v(1-su)=0 .
$$
In case of failure the nonzero row on the right has positive image rank. This rank, restricted by central events $h\in E$, is a measure absolutely continuous with respect to Lebesgue measure by the local rank integral. Take $F$ where its density is positive. Whenever $|J\cap F|>0$, one has $z_Jv\notin A(z_Ju)$. This works also for $u=0$ and any $v\ne0$.

## 2. Selecting disjoint positions and total intervals

Suppose uncountably many ordered $r$-tuples of distinct coordinate indices have pairwise disjoint sets of entries. Attach to each tuple a positive-measure set of total scores $F$. One can select a sequence of distinct tuples $i_n=(i_{n,1},\ldots,i_{n,r})$ and pairwise disjoint open intervals $J_n\subset(0,1)$ such that

* $|F_n\cap J_n|>0$ for the set belonging to the selected tuple,
* the closure of the sequence in $I^r$ contains a copy of the Cantor set on which each coordinate projection is injective.

First retain an uncountable family with $|F|\ge\epsilon>0$. In every relatively open box containing uncountably many tuples, all but countably many of them are condensation points of the family there. The exceptions are covered by countably many basis elements with countable intersections. Choose two condensation points from the family and shrink around them to two boxes with disjoint closed projections in each coordinate separately. This is possible by disjointness of the entries across tuples. Iterating with closures inside the parent and diameters tending to zero gives a binary tree of boxes. Its branch limits form the required Cantor set.

Enumerate the boxes. At each step choose an unused tuple in the indicated box. Choose a new open interval meeting its $F$ positively, with closure disjoint from the previous closed intervals, and length below $\epsilon 2^{-n-2}$ for $n\ge0$. Less than half the initial budget has been used at every finite step, so such a small interval exists. The selected tuples accumulate at every branch limit.

## 3. A single module testing all maps

List all sequences
$$
             (i_n,J_n,u_n)_{n\ge0}
$$
of either arity $r=1,2$ with the following properties. The index tuples have disjoint entries within and across tuples, and the indicated Cantor set exists in their closure. The $J_n$ are pairwise disjoint open intervals in $(0,1)$. The $u_n\in A^r$ are arbitrary, including zero. There are at most $\mathfrak c$ such sequences since $A$ is separable in rank.

Proceed through this list in order of the initial ordinal of its cardinality. For each datum choose a subsequence along which the index tuples converge to a point of its Cantor set **none of whose coordinates have previously been used as limit coordinates**. Fewer than $\mathfrak c$ numbers are excluded, and each rules out at most one point per coordinate by injectivity. The Cantor set has no isolated points, so take a subsequence as stated. Thin it again so the centers of the corresponding $J_n$ converge in $[0,1]$. Their lengths tend to zero. Two selected sets of coordinate indices from different data meet only finitely, since an infinite overlap would force a shared limit coordinate.

For this subsequence insert one vector $v$ whose row at $i_n$ is $z_{J_n}u_n$ and which is zero elsewhere. The vector lies in the rank completion of the finite support module since the tail has support rank at most the sum of the remaining interval lengths. Let $Y$ be the **algebraic** left $A$-submodule generated by all these vectors and $A^{(I)}$. It has rational dimension exactly $\mathfrak c$ by the displayed generators and the independent $e_i1$.

Two features of $Y$ will be used repeatedly.

* For each selected subsequence and every $y\in Y$, its rows $y_{i_n}$ belong to $A(z_{J_n}u_n)$ for all but finitely many selected $n$. Only the vector inserted for that datum can contribute infinitely many rows by the finite overlap property. A zero datum thus forbids infinitely many nonzero entries there.
* Every $y\in Y$ is supported on a finite set of indices **locally on a conull open set of total scores**. For a single inserted vector this holds off the interval endpoints and the one accumulation point of the centers. Removing these points leaves an open set of full measure where a small interval meets at most one contributing interval. Intersect the finitely many such open sets needed for an element of $Y$. Consequently there is a countable family of open intervals covering almost all total scores on each of which $z_J y$ has finite coordinate support.

## 4. A scalar quotient on maps commuting with the total cuts

Consider **any** rational map $T:Y\to Y$ commuting with all interval projections $z_J$. Write
$$
                         T_{ji}(x)=(T(e_i x))_j,\qquad x\in A .
$$
These coordinate maps commute with interval projections. No continuity is assumed.

**Most diagonal entries are the same left multiplication.** For a tuple $i$ of distinct coordinate positions of length one or two write $T_{ii}$ for the corresponding square block, so $T_{ii}(u)$ means the output row there from input supported on that tuple. Call the tuple bad if
$$
                         T_{ii}(u)\notin Au
$$
for some row $u$. There is no uncountable family of pairwise disjoint bad tuples. Otherwise choose witnesses and apply Section 2 to their defects from Section 1. Submit the resulting sequence with the chosen $u_n$ to Section 3. On its selected subsequence the inserted $v$ has
$$
                   z_{J_n}(Tv)_{i_n}=z_{J_n}T_{i_n i_n}(u_n)
                                  \notin A(z_{J_n}u_n).
$$
The equality follows by applying $T$ to $z_{J_n}v$, which has no other input coordinates. This contradicts the first feature of $Y$ applied to $Tv$.

A maximal disjoint family of bad tuples is therefore countable. Its entries form a countable set $J_T\subset I$ meeting every bad tuple. On any two distinct coordinates $i,j$ outside $J_T$, testing $(x,0)$ and $(0,x)$ forces $T_{ji}=T_{ij}=0$. Testing $(1,1)$ forces $T_{ii}(1)=T_{jj}(1)=b_T$, independent of the indices. Testing $(x,1)$ now forces $T_{ii}(x)=b_T x$. Thus
$$
             T(e_i x)-e_i b_T x
                     \text{ is supported on }J_T\quad(i\notin J_T).      \tag{2}
$$

**A column only reaches countably many rows.** For fixed $i$ suppose uncountably many $j$ have $T_{ji}(x_j)\ne0$ for some $x_j$. Apply Section 2 with single indices $j$ and the defects of these outputs from zero. Submit that sequence of indices and intervals with all $u_n=0$. On its selected subsequence, paste the corresponding $x_{j_n}$ along $J_n$ to obtain $x\in A$. The sum converges by the interval bound and completeness of $A$. By commutation with $z_{J_n}$, each output of $T(e_i x)$ at $j_n$ is nonzero on its indicated interval. This contradicts the zero datum.

For any countable $J\subset I$, write $Y_J$ for the subspace supported on those positions. It follows that $T(Y_J)\subseteq Y_{J'}$ for some countable $J'$. Use the union of the countable output sets of the individual columns in $J$. For a general $y\in Y_J$ use the second feature of Section 3 to check the claim on countably many intervals covering almost all the total scores. A coordinate in $A$ vanishing there vanishes by the rank integral. This step never exchanges $T$ with an infinite sum.

In particular (2) extends to
$$
        (T-b_T)Y\subset Y_{J''}\quad\text{for a countable }J''\subset I .   \tag{3}
$$
Take the union of $J_T$ and all the output coordinates from $J_T$, then use the same local finite-support argument. Conversely a nonzero left multiplication cannot have range in any such subspace since it acts on all the $e_i1$. Thus $b_T$ is unique. The maps with countably supported range in this sense form a two-sided ideal in the ring of interval-commuting maps by the preceding paragraph. Consequently
$$
                             T\longmapsto b_T
$$
is a unital ring homomorphism onto $A$ splitting the left multiplication action. This proves multiplicativity even on discontinuous maps.

## 5. From the quotient to the universal test

If $T$ preserves the raw cuts, take an index outside $J_T$ in (2). Applying the inclusion to $e_i x$ for $x$ in a cut on the regular module shows that $b_T$ carries that cut into itself. Its graph is distinguished. Thus $b_T\in C$ by [the graph test](RIGIDIFICATION.md#1-the-test). Conversely each $b\in C$ acts by left multiplication preserving all labels, with scalar quotient $b$. This proves (1).

For a literal binary group action take the finite sum of copies of $Y$ indexed by $g\in\Gamma=\mathrm{GL}_3(\mathbb F_2)$, interpreting a label $P$ in slot $g$ as $g^{-1}P$ on $Y$. The group now acts by left permutation of slots. Every block of a cut-preserving operator commutes with the total interval projections, since relabeling fixes the total. The quotient calculation therefore applies entrywise. For an off-diagonal block from slot $g$ to slot $h$, the coefficient $b$ takes each cut $C_0$ on the regular module into $h^{-1}g C_0$ by the same single-coordinate test. By [the frame intertwiner theorem](INTERTWINERS.md) it is zero. Diagonal blocks give coefficients in $C$. Composing the matrix quotient with any one diagonal coordinate gives a unital homomorphism into $C$. This model still has literal meets and dimension continuum.

Any field acting in $E_{\rm cut}$ on this last example maps injectively to $C$ by simplicity. In $C$ any two distinct members of the field differ by a unit, so have distance one. The ring $C$ is separable, hence the field is countable. Choose representatives of all its images as $B$-valued functions on $X$. The field identities, including inverses, hold simultaneously off one null set by countability. Evaluating at any point left over gives an embedding into $B$. Conversely every subfield of $B$ acts by its constant distinguished graphs in every faithful realization. This proves the theorem.

The same proof for any nonzero simple unital rational algebra shows that a universal action forces the algebra to embed in a commutative ring. A commutative simple unital algebra is a field. Thus there is no additional noncommutative case. In particular a conjugacy $LUL^{-1}=U^3$ by cut-preserving units with $U^3-U$ also a unit of that ring is impossible on the example, since a commutative quotient would take that unit to zero. The [other construction](RIGIDIFICATION.md) rules out even injectivity of that difference.

The module $Y$ has a faithful completion, the completed free module on $I$. In fact $Y$ is dense there by construction. It is a proper submodule by the field obstruction applied to $\mathbb Q(\sqrt{-1})$ and the [complete-module actions](MODULES.md#6-universal-actions-by-the-matrix-rank-completion). By [multiplicity](MULTIPLICITY.md), the completion is isomorphic on all ranked labels to the original Gaussian realization.
