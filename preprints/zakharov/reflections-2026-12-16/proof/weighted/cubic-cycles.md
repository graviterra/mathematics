# Why the 116 arithmetic witness cannot be a polytope

The [two-range argument](exceptions.md) has a numerical witness with seven carriers having one private site each and one collinear family having 29 private midpoint pairs. Here are two independent obstructions to that witness. Both are written arguments beyond the numerical certificate. They do not exclude every configuration of size 116.

## A restriction on sums of cubic rows

Suppose the private sites on one carrier lie on a line. Count the h unordered pairs of original vertices whose midpoint is private there. Assume the size-or-chord condition, the line and plane caps 2 and 4, the 32-vertex carrier cap, and cubic independence whenever the number of carrier vertices exceeds 20. Then **h ≤ 26**.

Work in affine four-space, embedding the carrier’s span there if necessary. Connect the vertices in each counted pair. The midpoint line has a fixed direction d. Every vertex has at most two partners, all on the reflection of its own parallel line across the midpoint line. Vertices on the midpoint line itself span at most a single edge. Off the line, every component occupies two parallel lines with at most two vertices on each. Thus the components are paths, isolated vertices and four-cycles. Write k for the number of cycles.

If h > 26, there are more than 20 vertices and cubic independence holds. Write E(x) for evaluation on polynomials of degree at most three. The span of E(x)+E(y) over the edges has dimension h−k. In the vertex basis each path has independent edge sums by successively removing an end, and each four-cycle has exactly one alternating dependence.

Place the origin on the midpoint line. The polynomials depending only on the three transverse coordinates form a 20-dimensional subspace of the 35-dimensional cubic space. At each pair the transverse coordinates are opposite, so the restricted sums see only the constant and six quadratic terms. Their rank is at most seven. Allowing the other fifteen coordinates gives

    h − k ≤ 7 + 15 = 22.

Any cycle has four cross-midpoints on the line, at least three of them distinct. If the line contains two old vertices, those vertices and the off-line four lie in one plane, contradicting the plane cap. Thus there are exactly three private sites by the size-or-chord assumption. For each cycle the two parallel pairs have equal spacing, since their four cross-midpoints give only three positions. The three midpoints form an arithmetic progression. Write them as q−d, q, q+d, rescaling d once for all cycles. The four old vertices of each cycle have the form q±v±d with independent signs.

For every cycle take the difference between the cubic row sums of the two diagonals,

    E(q+v+d) + E(q−v−d) − E(q+v−d) − E(q−v+d).

On a cubic f this evaluates to 4 times its Hessian at q applied to (v,d). Indeed constant and odd terms about q cancel, leaving the displayed mixed second derivative. With d fixed the resulting functional is linear in v. The functionals from all cycles span at most four dimensions. They are independent by disjointness of their nonempty supports in the independent vertex rows. Hence k ≤ 4, giving h ≤ 26 and a contradiction.

## The degree patterns give a second obstruction

Even replacing 29 by 26 leaves the same arithmetic witness feasible, since 132 + 7·11 + 26 = 235. The vertex degrees give a separate test.

Every one of the 22 colors of size five with 11 incidences has four vertices of degree two and one of degree three. Here all carriers except one have a single private site, and the exception has collinear private sites. As in [the incidence argument](exceptions.md#an-intersecting-family-of-two-element-sets), the four two-element sets are pairwise intersecting.

* If all four coincide, their six midpoints give at least five distinct exact-pair points and cannot be collinear.
* A triangle with one pair repeated requires two different carriers with at least two private sites each, from the repeated pair against the two singletons.
* A star containing at least two sets gives at least three private cross-midpoints on its central carrier. They must be collinear here. Any block against its complement therefore has two vertices on each side. If there were at least three blocks, some block would be a singleton with a three-vertex complement. Hence there are exactly two blocks of two. This produces a four-cycle on the exceptional carrier.

The 22 colors would give 22 disjoint four-cycles on one carrier with at most 32 vertices. This is impossible even without the mixed derivative argument. The example illustrates why the numerical budgets can admit counts that cannot be realized together.

