# From two signs to a coherent model

Use the [definitions in Sections 2–5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=4) with entropy in bits. Multiply all scores by $\sqrt{\log 2}$ for natural logarithms. A flag is a decreasing family of subspaces. Its cut at $a$ keeps scores at least $a$. Upper-tail probabilities are ranks. The joint law of two flags is read from intersection ranks. Write $\boxplus$ for twice the metric midpoint.

**Construction theorem.** The ranks in [Selection](Selection.md) give a rational model on all uniform paths satisfying (O1)–(O7), exact independence (A2) and generation by metric closure (A3). Uniform means that each partition separately has equal-sized cells. Loss times can have either sign. Keeping the extra steps in [the last stage](Alphabets.md) gives a model on arbitrary paths.

We use [a consistency input from the released Lean project](Consistency.md). The purpose here is to prescribe one model and reduce the symmetry tests. We do not reprove the upstream existence theorem.

## 1. What we read from the table

Use countably many bits and every permutation of a finite cube, extended by the identity outside it. Take two unit flags $E_i^+,E_i^-$ per bit and all their translates. The indices are actual partitions of the space of infinite bit strings.

* A positive label records the two halves given by the bit. A negative label pairs each point with the point differing only at that bit. Permutations transport the halves or pairs. The distinction matters when padding a support.
* On one coordinate the two-flag law is $(Z,-Z)$ with $Z$ standard normal. Relabeling acts by rank-preserving lattice automorphisms. All finite rational matrix constructions on disjoint blocks satisfy the exact box identity. A box has all columns in the first space and all rows in the second.
* For finitely many disjoint blocks, replace each primitive reading on a block by the sum of its transported copies on $q$ fresh blocks divided by $\sqrt q$. Use block bijections respecting the complementary supports for both signs. Use the same copy maps on every occurrence from that block. Different blocks can have different $q$. Ranks of terms in these readings stay unchanged.
* Put $T^\pm=E_1^\pm\boxplus E_2^\pm\boxplus E_3^\pm$. Let $g$ flip the third bit precisely when the first two are both one. The only special symmetry equations on sums are
  $$
  r((T^+)^0\cap(gT^+)^0)=r((T^-)^0\cap(gT^-)^0)=1/2 .
  $$

No covariance for overlapping incomparable readings is supplied. The orbit, rank and replication requirements range over arbitrarily large supports. Checking one three-bit cube in isolation would omit these requirements.

## 2. Read a product chart

Assign real coefficients $t_i$ on independent coordinates. Use the corresponding sign of each flag with weight $|t_i|$. A zero coefficient contributes zero. Read the sum by upper rectangles of the product of the flags. A common permutation of the underlying outcomes gives another chart.

For **two weight lists in one chart**, split the two flags of each coordinate on finite grids. They have cell masses given by the same normal variable and its negative. Product rectangles have product rank by (A2). Finite unions of upper rectangles have the masses of their unions by the [grid argument](../threshold/Extension.md#1-necessity-and-equal-counts). Indeed intersection with a space on an independent block preserves sums on the first block, by applying the dimension formula and (A2) to the summands, their sum and intersection. Add cells in order respecting the upper sets. Over a new first-block cell the increment is its mass times the mass of its allowed second-block fiber. Iterate. Passing to finer grids gives the joint law
$$
           \left(\sum_i t_i Z_i,\ \sum_i u_i Z_i\right)
$$
with independent standard normals. This describes intersections within a chart. It makes no simultaneous classical coupling claim across charts.

The chart is Euclidean for the flag distance. Straight segments give the unique metric midpoints by [the interpolation inequality](../absolute-independence/REDUCTION.md#1-interpolation-in-the-rank-lattice). Thus adding coefficient vectors gives $\boxplus$ in the chart, even with repeated or opposite coordinates. In the entire space each argument of $\boxplus$ is 1-Lipschitz. Nonzero weighted sums have cuts given by rank limits of finite grid expressions. The zero flag has the whole space at $a\le0$ and zero otherwise.

For **two different charts** put them on one support. Repeat that entire support $q$ times. Primitive replication preserves every finite expression and hence the joint cut ranks of the two sums, by grid approximation. After replication they are the normalized sums of $q$ copies of the original readings, by regrouping separately in each chart. Their joint law is the normalized independent convolution of the original two-flag law, by the two-grid argument on disjoint blocks. This holds for every $q$. The two-dimensional central limit theorem gives a centered Gaussian pair, possibly singular. We have proved (O3) on chart readings before interpreting paths.

## 3. One gate suffices

For either sign the two totals $T,gT$ have variance three. If the angle is $\theta\in[0,\pi]$, the joint median has rank $1/2-\theta/(2\pi)$ by rotational symmetry of a normal pair in the plane. Thus $\theta=0$ and their squared distance $6-6\cos\theta$ vanishes. The entire flags coincide. This holds on any three coordinates by conjugation. All other positive halves and negative pairings are fixed under a disjoint gate. Adding the other independent scores extends the identity to the total on every padded cube.

Complements of coordinates also preserve both totals. To flip a target when many specified bits are one, let $c$ be the last control, $a$ the AND of the others, $b$ a borrowed bit and $t$ the target. Apply $A,B,A,B$ in that order with
$$
 A\colon b\gets b\oplus a,\qquad B\colon t\gets t\oplus bc .
$$
The two additions give $(b\oplus a)c\oplus bc=ac$. The initial $b$ is restored for either value. The recursive call for $A$ can borrow $t$. Two controls are the original gate. For one control use both settings of the borrowed bit as the second control, conjugating by a complement. Zero controls means an ordinary flip.

The resulting permutation acts independently of the borrowed bit and leaves it unchanged. It therefore fixes its two signs. Recover the active positive total by adding the borrowed negative to the padded positive total, and likewise with signs exchanged. Both cancellations take place inside one chart. [Lean checks this argument from the angular and action identities](lean/TetraStereo/Combinatorics/TwoMedians.lean).

Conjugating by complements permits any control values. With all other active bits as controls these are edge transpositions. They generate every permutation since the cube is connected. Transpose the endpoints of a simple path by walking its edges forward, then all except the last in reverse. **Both full totals are invariant under every permutation of their cube.**

## 4. The signed path formula

On a binary cube every uniform chain admits labels making its partitions initial segments of the coordinates. Child counts are ratios of powers of two, the same at each parent on a given level. Label the children by the corresponding number of bits and continue down the tree. In this chart let $t_1\ge\cdots\ge t_d$ be the loss times, $P_j$ the positive total on the first $j$ bits and $N_d$ the full negative total. Set
$$
 F(x)=(t_d)_+ P_d\ \boxplus\ (-t_d)_+ N_d
       \ \boxplus\ \mathop{\boxplus}_{1\le j<d}(t_j-t_{j+1})P_j .
$$
Use the zero flag on the empty support. The coefficient of each coordinate telescopes to $t_i$.

Each term with a nonzero prefix coefficient is intrinsic. A permutation respecting that level factors as a permutation of the prefix followed by a permutation within each prefix fiber. The first fixes the prefix total by Section 3. The second fixes each positive prefix bit by its actual half partition. The full negative total is invariant by Section 3 as well. Hence the answer is independent of the labels. Enlarging support inserts zero times and leaves the reading unchanged in a product labeling. This proves equivariance (O1).

For a common chain adapt once. The dot product of the loss lists is the entropy integral (O2). Scaling and shifts have the required formulas. For the shift distance translate both lists by a common real constant. Each travels along a complete geodesic and stays a fixed distance from the corresponding translated constant list. Their mutual distance is convex and bounded above on the real line, hence constant. This proves (O4) and (O6).

Disjoint charts concatenate, giving (O5). Every chart reading is approximated by terms on its own support. In a replicated chart use the transported labels in each copy. Regrouping the weights gives exactly the prescribed normalized copies of each path. Thus primitive replication passes to all column tests (O7), with one common diagram for every column. Continuity preserves (A2). [Continue to all alphabets](Alphabets.md).
