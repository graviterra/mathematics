# The sharp bound with independent sign changes

[Dimension-six descent](README.md) · [The 96 labels in Lean](../../../TetraStereo/Combinatorics/ZakharovSixLower.lean) · [The finite record argument](../../../TetraStereo/Combinatorics/ZakharovSixRecords.lean)

**Theorem.** Suppose an [admissible array](README.md#what-must-be-proved) over a field $K$ of characteristic zero is invariant, after an invertible affine change of coordinates, under changing any signs independently. The following bounds hold.

| Dimension | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Maximum number of labels | 2 | 4 | 8 | 20 | 40 | 96 |

The amplitudes may vary from orbit to orbit, even on a shared axis. In particular no [critical array](exchange-criterion.md) of size at least 97 has this symmetry. [Lean](../../../TetraStereo/Combinatorics/ZakharovSixSigns.lean) checks the support counts from the reduced rules. It also checks the [three-orbit table](../../../TetraStereo/Combinatorics/ZakharovSixSignRatios.lean) and a [four-test alternative for the square](../../../TetraStereo/Combinatorics/ZakharovSixSignSquare.lean). The geometric reduction to these hypotheses remains a written proof. The argument does not assume that an arbitrary admissible array can be made symmetric.

The new restriction concerns three orbits in five coordinates. Their supports will force a ratio of two on a specific axis. A cycle of odd length then rules out the last possible family above 96.

## Cubes and pairs of supports

Use coordinates in which the sign changes act. A sign orbit has a **support** $S$, the set of its nonzero coordinates, and contains $2^{|S|}$ labels. Admissibility precludes repeated labels. We use the following two rules.

* The presence of one orbit forbids any other label in its coordinate span.
* If two supports are $I\cup\{a\}$ and $I\cup\{b\}$ with $a,b$ distinct and outside $I$, the two orbits together forbid any further label in the coordinate span of $I\cup\{a,b\}$.

First work at an odd prime $p$ where the array is hollow, meaning that a zero sum of length $p$ must be constant. In one active coordinate, $p-1$ independent choices between pairs of distinct entries can give any total. Indeed adjoining a two-element set to a nonempty proper subset of the prime field increases its size by at least one, since a nonzero translation generates the field. Thus $p-1$ choices from the first orbit cover its entire span by independent signs. This also holds for the origin alone. For the second rule, the projection to $a,b$ consists of the four points $(\pm u,0),(0,\pm v)$ with $uv\ne0$. After scaling, the sum and difference of the two coordinates identify them with $(\pm1,\pm1)$. First prescribe both those sums. Each chosen projected point fixes which orbit to use. On every coordinate in $I$ the $p-1$ signs still vary independently with nonzero amplitudes. This covers the entire indicated span. In both rules an extra label could be offset by those $p-1$ choices.

For a [prime limit field](../../../TetraStereo/Combinatorics/ZakharovSixReverse.lean#L16) apply reverse transfer to representatives of all amplitudes, keeping the signs and zeros. The finitely many required nonzero entries stay nonzero on a set in the ultrafilter.

Here are details for arbitrary $K$. On each subset choose a basis of the rational-valued affine readings, clear denominators and keep the coefficients realizing these integral rows. A finite system of polynomial equations over $\mathbb Q$ records all such realizations, the sign assignments and inverses of the nonzero amplitudes. It has a solution in $K$, so by the weak Nullstellensatz it has a solution in a number field. Write the finitely many entries as polynomials with rational coefficients in one primitive element, with integral minimal polynomial after taking the primitive element integral. Reduce at primes where this polynomial has a root, avoiding the finitely many denominators. There are arbitrarily large such primes. Indeed, translate the polynomial $f$ to have $f(0)=c\ne0$. For any finite list of excluded primes with product $M$, the integer $f(cMt)/c$ is one modulo $M$ and has absolute value greater than one for large integers $t$.

These reductions are hollow at all sufficiently large good primes. Indeed each mixed zero sum gives integral averages of the chosen integral rows on its exact support, since the rows are affine modulo the prime. If this happens at infinitely many primes, the support and the bounded integral averages repeat at two distinct primes $p,q$. Taking integers $a,b$ with $ap+bq=1$, the signed combination using $a$ on each term of the first list and $b$ on each term of the second agrees with the positive average of the first list on every basis row. This contradicts admissibility of the original array. This is the [record lemma](../../../TetraStereo/Combinatorics/ZakharovSixRecords.lean#L70).

In particular the supports are distinct and form an antichain. For an array of more than $2^d$ labels in dimension $d$, no support has size $d$ and at most one has size $d-1$.

## A test for a comparison on several orbits

A comparison seeks agreement between strictly positive rational masses and signed integral masses, each of total one, on every rational-valued affine reading of the chosen labels. Consider several orbits. Choose strictly positive rational totals $\lambda_U$ and signed integer totals $s_U$ on them, both summing to one.

Treat each coordinate separately. Omit any identically zero coordinate. If its nonzero amplitudes span a rational line in $K$, rescale it so the amplitudes $m_U$ are nonnegative integers of gcd one, choosing representatives up to sign. Set
$$
M=\sum_U \lambda_U m_U,\qquad
q\in\{0,1\},\qquad q\equiv\sum_U s_U m_U\pmod2.
$$
If $M>q$, keep both signs wherever available. One can realize the positive mean $q$ by choosing the positive sign with probability $(1+q/M)/2$ in every contributing orbit. Take the product of these choices for the different coordinates. To realize $q$ on the signed side, start with mass $s_U$ on a single representative of each orbit. Moving an arbitrary integer between points differing just in the chosen sign changes that coordinate by any multiple of $2m_U$. Bézout's identity gives every required even adjustment without changing any other coordinate. If $M=q=\sum_U s_Um_U$, one may instead fix the positive sign throughout this coordinate on both sides.

If the amplitudes do not span a rational line, retain both signs, with equal probabilities for that coordinate. Every rational-valued affine reading on the retained labels ignores the coordinate. Indeed sign differences show that twice its coefficient times each amplitude belongs to $\mathbb Q$.

Thus, whenever the stated choices work simultaneously and at least two labels remain, they give a forbidden comparison. All retained labels receive positive mass. On the coordinates with commensurable amplitudes the two means agree in $K$ itself.

**Dropping a common active coordinate.** From any subfamily in which one coordinate is always nonzero, project away that coordinate and retain one label per sign pair. The projected array is admissible. Indeed, lift any forbidden comparison with its positive and signed totals on the projected labels. Apply the one-coordinate argument just given to those pairs. If the primitive amplitudes are not all one, then $M>1$. If they are all one, use the constant positive sign. In the case of incommensurable amplitudes keep both signs. A rational-valued affine reading on the lifted support descends after subtracting its last-coordinate term, which is rational-valued when both signs are retained by taking sign differences. With a constant sign and constant amplitude absorb that term into the affine constant. The old comparison therefore lifts, a contradiction. Coordinates identically zero can also be dropped.

## Three orbits in five coordinates

Suppose three supports $A,B,C$ have sizes $4,3,3$ and $B\cap C=\{z\}$, where $z$ is the coordinate missing from $A$. The pairs $B\setminus\{z\}$ and $C\setminus\{z\}$ partition $A$. Every coordinate is therefore present in exactly two of the three orbits.

**Claim.** The $z$ amplitudes in $B,C$ have ratio two up to sign and reversal. In fact, after naming the larger one $B$ in the primitive scaling, reordering the four other coordinates and scaling each coordinate separately, the amplitudes are forced to be

| Orbit | $x$ | $y$ | $u$ | $v$ | $z$ |
|---|---:|---:|---:|---:|---:|
| $A$ | 2 | 1 | 1 | 1 | 0 |
| $B$ | 1 | 0 | 1 | 0 | 2 |
| $C$ | 0 | 2 | 0 | 1 | 1 |

Use odd signed totals on all three orbits and initially $\lambda_U=1/3$. For a coordinate with two commensurable amplitudes in primitive scaling, the comparison test is strict unless they are $2,1$ in some order. Indeed if their sum is even then $q=0$, and an odd sum is at least three. For each $2,1$ pair draw an arrow from the orbit $U$ with amplitude two to the absent orbit $V$. On this coordinate
$$
 M=1+\lambda_U-\lambda_V,\qquad \sum_W s_Wm_W=1+s_U-s_V .
$$

The directed graph must be strongly connected. Otherwise perturb the three positive totals slightly from equality, staying constant in each strongly connected component and strictly decreasing along arrows between components. This is possible by ordering the components and subtracting a common mean from the perturbations. Choose odd signed totals summing to one, constant in each component. Give a singleton component $-1$ and each other orbit $1$. Arrows between components now give strict inequalities. Within a component fix the positive sign, since both means are one. Every previously strict inequality stays strict for small perturbations. This is a forbidden comparison. In particular there are at least three arrow coordinates, and an arrow into $A$ must come from $z$.

Each orbit also needs a coordinate where its amplitude equals that of its partner up to sign. Otherwise put signed mass one on that orbit and zero on the others, with positive masses $1-2\epsilon,\epsilon,\epsilon$ in the same order. On a commensurable coordinate where the chosen orbit has amplitude zero or an even amplitude, $q=0$. At an odd amplitude greater than one the test is strict for small $\epsilon$. At amplitude one its partner has amplitude at least two, so $M\ge1$ and equality allows the positive sign to be fixed. This again gives a comparison.

At least two coordinates are needed for those equal pairs. There are only five coordinates, so the three arrows form a directed three-cycle. With $B\to A$ at $z$ the others are $A\to C$ and $C\to B$. The two equal pairs must be on $A,B$ and $A,C$ to include both $B,C$. This proves the table.

### Three fixed tests for the same table

The [direct Lean proof](../../../TetraStereo/Combinatorics/ZakharovSixSignRatios.lean) works even with additional coordinates common to all three orbits. It assumes the primitive visible rows have the specified zero patterns and that every candidate comparison fails on at least one of them. Take positive masses $(1/2,1/4,1/4)$ and signed totals $(-1,1,1)$. If the primitive entries are $(a,b,c)$, the positive amplitude is $(2a+b+c)/4$. A strict test or a fixed positive sign works except when $a=0$ and $b+c=3$. In particular at $a=1$, $b+c=2$ both means are one. The exception forces the ratio two on the missing coordinate. With the same signed totals and masses $(1/5,2/5,2/5)$ one forces an outgoing arrow. With signed totals $(1,0,0)$ and the first masses one forces an equal pair. Cycling these tests and using the two missing pairs gives the displayed table up to swapping the last two rows.

### Constraints on every further orbit

In the scaling of the table, **the amplitudes of any additional orbit on $x,y,z$ can be taken to be nonnegative integers with sum at most three**.

To see this, give the additional orbit signed mass zero and positive mass $\delta>0$. Keep all three old signed totals odd with sum one. A new amplitude on an arrow coordinate outside $\mathbb Q$ makes the coordinate invisible when both signs are kept. A nonintegral rational amplitude reduces the primitive unit to at most half the old one, so the required signed target in the old scaling has magnitude at most $1/2$. In either case this arrow imposes no tight constraint near the old equal masses. The two nonarrow coordinates still have target zero if commensurable, since the old pair has equal amplitudes and odd signed totals.

If any arrow disappears this way, the remaining arrows form an acyclic graph. Perturb the old equal masses to make all remaining inequalities strict, then scale those masses by $1-\delta$ and take $\delta$ sufficiently small. This yields a forbidden comparison. Hence all three new amplitudes on the arrows are integral up to sign. Denote them by $d_e\ge0$ on arrows $e$ and their average by $\bar d$. If $\bar d>1$, choose rational numbers $\beta_U$ of sum zero satisfying
$$
 \beta_U-\beta_V=\bar d-d_e\qquad(e=U\to V).
$$
The right sides sum to zero around the cycle. Use masses $(1-\delta)/3+\delta\beta_U$ on the original orbits. Each arrow now has $M=1+\delta(\bar d-1)>1$, again impossible. This proves the constraint.

## Four coordinates around a fifth axis

The following five supports cannot coexist in dimension five. Take $A$ on four coordinates partitioned into two pairs. For each choice of one coordinate from each pair take that choice together with a fifth coordinate $z$. The four choices are the edges of a complete bipartite graph with parts of size two.

Group the four edges into the two pairs of disjoint edges. Each pair with $A$ gives the table. Call the orbits with $z$ amplitudes two and one the high and low orbits of the pair. The primitive units at $z$ for the two tables agree up to sign, since each table requires the other table's unit to be an integer multiple of its own.

Fix one table. Its $x,y$ must lie in the same part. Otherwise the edge containing both would be an additional orbit with all three arrow amplitudes nonzero. By the sum bound all three would be one. In particular its $z$ amplitude makes it low. But on a coordinate shared with $A$ a low orbit has the same or twice the amplitude of $A$, whereas its $x$ amplitude would be half that of $A$.

Both tables must use the same part for their two arrow coordinates other than $z$. Indeed the two high edges intersect in one coordinate. If the tables used different parts, this coordinate would be $x$ in one table and an equal pair with $A$ in the other. The second high orbit would then have amplitude two there in the first scaling, and two at $z$, violating the sum bound. Moreover both tables choose the same $x$ in that part. Reversing $x,y$ would give amplitude $1/2$ at the original $y$ for the other high orbit, violating integrality.

Consequently both high orbits have the displayed $B$ amplitudes with either $u$ or $v$ present, and both low orbits have the displayed $C$ amplitudes with either $u$ or $v$ present. Give $A$ signed mass $-1$, each high orbit signed mass one and each low orbit zero. The targets in order $x,y,u,v,z$ are $(0,1,0,0,0)$. Give $A$ positive mass $1/5$, each high orbit $1/10$ and each low orbit $3/10$. Then $M_y=7/5$ and all other $M$ are positive. The comparison test gives the contradiction.

### Four fixed tests for the square

There is a shorter way to rule out the square once the two tables are given. It avoids the estimate on further orbits. Order the five orbits as $A,B,C,B',C'$, with $B,B'$ the two high orbits. Number the first table's ordinary coordinates $x,y,u,v$ as $0,1,2,3$. The second table assigns them in some order $x',y',u',v'$. Since the two high edges meet in one coordinate, $x'$ and $u'$ have different parity. This leaves sixteen orders.

Normalize separately on each ordinary coordinate. In units of half the amplitude of $A$, a high orbit has entries $1,2$ at its two active positions, and a low orbit has entries $4,2$. Divide the whole column by two unless it contains a one. The resulting column has an entry one. If the fifth coordinate is visible, its primitive column is $(0,2a,a,2b,b)$ with coprime positive integers $a,b$. The units can differ between the two pairs.

| Positive numerators over eight | Signed totals |
|---|---|
| $(1,1,1,1,4)$ | $(0,0,1,0,0)$ |
| $(3,1,1,1,2)$ | $(0,1,0,0,0)$ |
| $(2,2,1,1,2)$ | $(-1,0,0,1,1)$ |
| $(1,1,1,1,4)$ | $(-1,0,1,0,1)$ |

For a primitive column write $M$ for the dot product with the positive numerators and $S$ for the signed sum. The [kernel calculation](../../../TetraStereo/Combinatorics/ZakharovSixSignSquare.lean) finds one row of this table for each order that works on all four ordinary coordinates. In every column either $M>0$ and $S$ is even, or $M>8$, or $(M,S)=(8,1)$. All four tests work at the fifth coordinate. The second has even signed sum there and each other test gives $M\ge9$. If that coordinate is invisible it imposes no restriction.

In the strict cases choose $q=S\bmod 2$ and positive-sign probability $(M+8q)/(2M)$. The difference $q-S$ is an even integer, realizable by signed transfers since the column is primitive. At $(8,1)$ use the fixed positive sign. The theorem `transfer_certificate` gives the probabilities and integer transfers. Applying the earlier product construction yields the forbidden comparison. That last construction on the full array remains a written step.

## Counting the supports

For $d\le3$ the antichain and two-orbit rules immediately give $2^d$. In dimension three two supports of size two already exhaust their span. With just one such support there is room for at most one singleton. The lower dimensions follow in the same way.

For $4\le d\le6$ suppose the claimed bound is exceeded. Make a graph whose edges are the two-element complements of supports of size $d-2$. If there is a support $A$ of size $d-1$, write $z$ for its missing coordinate. Every other support contains $z$, so in this case use only the $d-1$ vertices of $A$ for the graph. Otherwise use all $d$ vertices. Let $m$ be the number of edges.

Every vertex has degree at most two. Indeed two edges at a vertex correspond to two supports whose union omits just that vertex. The two-orbit rule forbids every further support omitting the vertex. In particular the complements of smaller supports are subsets of the vertices of degree at most one. They have size at least three and contain no graph edge by the antichain property. If the graph has $v$ vertices, at most $2v-2m$ vertices have degree at most one, by summing the deficits from degree two.

**Dimension four.** With $A$ the other supports contain $z$ and at most one of the three remaining coordinates, contributing at most twelve labels in addition to eight. Without $A$, three or more graph edges leave at most two vertices of degree at most one, so the total is at most sixteen. With at most two edges the four possible singleton supports add at most eight more labels.

**Dimension five.** Without $A$, each coordinate is absent on at most twenty labels by dimension four. With $N$ labels the total number of absences, counting labels, is at least $3N-8m$ and at most $100$. Since $N>40$ is even, $m\ge4$. At most two vertices then have degree at most one and the graph alone gives at most forty labels.

With $A$, the graph has four vertices. Four edges would form the forbidden bipartite graph just treated. Three edges leave at most two vertices of degree at most one and give $16+24=40$. Two disjoint edges allow no independent triple, and two adjacent edges leave at most one possible triple among the vertices of degree at most one. With at most one edge the four possible triples add at most sixteen labels. A complement of size four precludes every other complement among those supports containing $z$. This proves the bound forty.

**Dimension six without $A$.** Each coordinate is absent on at most forty labels. Hence $3N-16m\le240$ and $N\ge98$ forces $m\ge4$. Five or six edges leave at most two vertices of degree at most one, giving at most $6\cdot16=96$. Four edges leave at most four such vertices. Their subsets of size at least three can contribute at most four triples of weight eight each, or one quadruple of weight four. Thus the total is at most $64+32=96$.

**Dimension six with $A$.** The graph has five vertices. Four edges leave at most two vertices of degree at most one and give $32+64=96$. Three edges leave at most four such vertices. If there are four, the degrees are $2,1,1,1,1$. The two neighbors of the degree-two vertex and one endpoint of the remaining edge are the only possible independent triples among them. Thus smaller supports add at most sixteen labels. For two adjacent edges there are at most four vertices of degree at most one, giving at most thirty-two further labels. For two disjoint edges every independent triple consists of the isolated vertex and one endpoint of each edge, again contributing at most thirty-two labels. For two disjoint edges there is no independent four-set. For two adjacent edges the only possible four-set consists of the four vertices of degree at most one. Choosing it excludes every potential triple by the antichain condition and adds only four labels.

For at most one edge, each pair of vertices occurs in at most two complementary triples. Three would give three supports of the same size, the third lying in the span exhausted by the first two under the two-orbit rule. Thus there are at most $\lfloor 2\binom52/3\rfloor=6$ triples. If there are only triples among the smaller complements this gives $32+16+48=96$. If a quadruple occurs, every triple contains the vertex it misses, giving at most four triples by the pair bound. With two or more quadruples every triple contains two specified vertices, giving at most two triples and at most five quadruples. Both totals are below 96. A complement of size five precludes all the other supports besides $A$.

The only remaining graph has five edges and is a five-cycle. For any two disjoint edges take the corresponding supports and $A$. Their one common coordinate is the vertex of the five-cycle outside those edges. Drop this common active coordinate. The resulting three supports are exactly the five-coordinate triple above. Thus the two $z$ amplitudes have ratio two up to sign and reversal. Disjointness of edges of a five-cycle is itself a five-cycle. Around that cycle the product of successive amplitude ratios must be one, but it is $\pm 2^j$ with $j$ an odd integer. This is impossible in characteristic zero. $\square$

## Attainment and scope

Binary sign cubes give the first three bounds. For twenty take in four dimensions the signs on the first three coordinates with last coordinate zero, and the signs on each of the first three axes separately together with the last coordinate, all amplitudes one. The sum on the first triple is odd modulo two, so an integral mean fixes at least one of those signs throughout a comparison. A nonzero last mean fixes the last sign too, leaving only a single label. For last mean zero the total signed mass of the two-coordinate orbits is even, so the other two coordinates of the first triple have odd signed mean and are fixed as well. This gives twenty. Taking the product with a sign pair gives forty by fixing its sign first. In dimension six take two triples and put signs on one whole triple and one axis of the other, in both orders. The [formal proof of the lower bound](../../../TetraStereo/Combinatorics/ZakharovSixLower.lean#L164) gives $6\cdot16=96$.

The upper bound also holds for hollow arrays with this affine symmetry over all sufficiently large prime fields. Otherwise pass to a fixed number of orbits by keeping an inclusion-minimal subfamily exceeding the bound. Each orbit has at most $2^d$ labels. Pass to a subsequence with the same supports, and use [forward transfer](../../../TetraStereo/Combinatorics/ZakharovSixTransfer.lean#L64) into a prime limit field on the normalized representatives. The limit retains all signs and nonzero amplitudes and violates the theorem. No explicit cutoff follows here. This rules out enlarging the 96-label construction within the stated symmetry class. An arbitrary admissible array need not have independent sign changes.
