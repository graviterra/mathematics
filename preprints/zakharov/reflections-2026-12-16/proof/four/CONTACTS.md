# A smaller proof interface for excluding 33 in rank four

Working note, handwritten mathematics only. This reorganizes §§2 and 6 of
Qian Peng and Peiwei Wu, *Rank-Four Erdős–Ginzburg–Ziv Stabilization and an
Upper Bound of 32 for the Lattice Constant*, 11 December 2026. The numerical
bound is theirs. This note replaces several steps of their argument. It
does not claim an independent Lean proof or improve their stated bound.

## Starting data

Suppose X consists of 33 lattice sites in its own rank-four affine lattice
and every subset has no integral strict convex combination in that subset's
own affine lattice. Work in coordinates identifying the full lattice with
Z⁴. Each point is a vertex, since a vertex candidate in the convex hull of
the others would give the forbidden combination on the support including
itself. The polytope P = conv X has no interior lattice point. The assumptions
and the vertex assertion here use the usual unit-configuration convention
that the forbidden subset has at least two points.

Use the following rank-three inputs from Peng–Wu Lemma 2.1. A line, plane,
three-flat contains at most 2, 4, 9 original vertices respectively. Any nine
in a three-flat have corners A₁,A₂,A₃ and pairs Bᵢⱼ⁺,Bᵢⱼ⁻ with sum Aᵢ+Aⱼ.
The differences of the pairs are all parallel and transverse to the corner
plane. The latter structure is stronger than the divisibility of the sum of
nine. One must verify it separately if only that divisibility is available.

A carrier is a proper face maximal among those having a nonvertex lattice
point in relative interior. Every nonvertex lattice point is contained in a
carrier because its minimal face is marked. Call a point private if it has
one carrier. A relative-interior marker of a carrier is private. An integral
strict midpoint of distinct sites has as its carriers exactly their common
carriers, since any face containing the midpoint contains both endpoints.

## Only overlapping carriers require localization

Cubic rows mean evaluation of all monomials of degree at most three. The 33
original rows are independent. For extra lattice sites whose carriers all
belong to a specified family of one carrier, or two carriers sharing at least
two vertices, every cubic relation vanishes on the original vertices outside
the selected union U. Consequently three independent extra rows relative
to U are impossible, since there are only 35 columns.

Here is a direct proof. Work over arbitrarily large odd primes p. Reductions
of X are p-hollow, meaning any p-term zero-sum with repetitions is constant.
Indeed, a nonconstant zero-sum has integral ordinary centroid z in the strict
hull of its support S. Then p(z−x) belongs to the lattice of differences of S
for x in S. For large p multiplication by p is injective on the quotient of
its saturation by this lattice, a fixed finite group for each of finitely many
supports. Thus z belongs to S's affine lattice, which is impossible. For
tuples containing an added point, the ordinary integral centroid lies on a
carrier containing every entry. Hence every outside vertex is protected,
meaning that the only p-term zero-sum through it is constant.

For a cubic annihilator h contract the modular zero-sum indicator
∏ⱼ(1−(∑ᵢ yᵢⱼ)^(p−1)) in p−1 or p−2 arguments with h. Surviving monomials use
at least four degrees per contracted argument. The first contraction is a
constant c, the second B has total degree at most four in its two arguments.
At a protected vertex x these give c=h(x)^(p−1), a diagonal B value
h(x)^(p−2) and zero off the diagonal. If one protected coefficient is nonzero,
all are nonzero. Rank B is at most 20 by grouping terms of first degree zero
or one in either argument, and ten remaining quadratic row monomials.
This proves the assertion for more than 20 protected vertices, including
the original independence claim.

Otherwise |U|≥13. Its vertices span the whole four-flat by the cap of nine
and retain that rank for all sufficiently large p. Since |U|≤9+9−2=16, at
least 17 protected vertices remain. Choose nonzero weights on this protected
set killing all 15 quadratic moments. The weighted row sum of B is affine
in its second argument, vanishes on U and therefore vanishes everywhere.
This contradicts the nonzero protected diagonal. Rational relations reduce
at sufficiently large primes after clearing denominators, giving the claim.

For implementation this is exactly the smaller-size branch of
Narrow.localize15 with the existing large-complement branch localize4.
The inequalities 33≤n and |U|≤16 suffice. No disjoint pair is used below.

## Two elementary rank tests replace interpolation and matroid partition

In a nonzero quadratic relation let T be its support, of homogeneous affine
rank r (ordinary affine dimension plus one). Then |T|≥2r. Indeed the affine
evaluation space of dimension r is totally isotropic in the nondegenerate
diagonal pairing with the support weights. In particular at most seven
points, all old vertices except possibly one, are quadratically independent.
For r=1,2,3 the caps on support are respectively 1,3,5, and for r≥4 the
bound 7 suffices.

In a cubic relation multiplication by an affine form means testing against
that form times every quadratic. The surviving weighted coefficients off
its zero set therefore form a quadratic relation. In particular, at most
eight original vertices in a three-flat together with one or two extra
distinct points there are cubically independent. A relation supported on
old vertices alone is excluded already. Otherwise choose a homogeneous
basis of the support starting with an extra point. Kill all but the last
basis point with an affine form. For ranks 2,3,4 at most 4,6,10 points
respectively occur before the cut. The nonempty remainder has at most
3,4,7 points respectively, at most one extra. This contradicts the
quadratic test. Rank one is immediate. The same proof works with nine
original vertices and just one extra point.

## Disposing of a nine with no convex positivity estimate

First, any site in the relative interior of a two-dimensional face has at most two
carriers. Indeed a ridge lies in exactly two facets and its lower-dimensional
subfaces cannot contain its relative interior. If the site lies on a smaller
face, apply this statement only when the two-dimensional face is known to
be its minimal face.

A site r in the relative interior of a quadrilateral ridge is private.
Otherwise use its two carriers F,G, adjoin r and relative-interior sites
q_F,q_G, and localize a necessarily nonzero cubic relation. Cutting by the
supporting form of G leaves ≤5 old vertices of F and q_F. The quadratic test
eliminates all their coefficients. Interchange F,G. Only the four common
vertices and r remain, impossible by the same test.

Now let F have nine vertices. Choose the primitive integral vector v along
the common direction of its three pairs. Since
Aᵢ+Aⱼ = 2Bᵢⱼ⁻ + kᵢⱼv, all three corners occupy at most two parities. Relabel
so A₁,A₂ have identical parity. Their midpoint m is integral and also the
midpoint of the lifts B₁₂⁺,B₁₂⁻. It lies in the relative interior of the
quadrilateral ridge over side 12 and so is private. Write λᵢ for projected
corner barycentric coordinates, and t for height in units of v, sheared
to vanish on the corner plane. The lifts over ij have heights ±sᵢⱼ. The
quadratic

    H = 4 ∑_{i<j} sᵢⱼ² λᵢ λⱼ − t²

vanishes on all nine vertices and H(m)=s₁₂²≠0 by substitution. No global
positivity claim is required. The cubic λ₁λ₂λ₃ vanishes on all nine and m,
but not at a relative-interior marker q. Thus m,q contribute two independent
rows modulo the original vertices.

If another carrier G meets F in at least two vertices, adjoin m,q and a
private marker r of G. If G has ≤8 vertices choose r in its relative
interior. Cutting by F leaves ≤6 old and r, so its coefficient vanishes.
If G has nine vertices choose its own private quadrilateral midpoint as r
and use its H times the supporting form of F for the same conclusion.
Either way the two independent rows m,q contradict the resulting relation.
Thus every nonvertex site on a nine is private, and no nine can have just
one private site.

## Remaining contact rules

An exact two-carrier site has at least two common vertices on its minimal
face, so neither carrier is a nine. Repeat the quadrilateral argument with
≤6 old exterior vertices on either side and ≤4 common vertices. There is
no such site. Consequently a nonprivate site lies inside an edge with at
least three carriers, since a ridge cannot have three incomparable carriers.

If F has at least two private sites and ≤8 old vertices, their two cubic
rows are independent modulo X by the rank test and localization. If another
carrier G met it in at least two vertices, then G is not a nine and its
interior marker is eliminated by the same cut leaving ≤6 old. This is
impossible. Every nonvertex site of a carrier with multiple private sites is
therefore private. Every carrier of a shared edge having an integral interior
point has a unique private site, called its center, and at most eight vertices.

Three equal-parity vertices of a multiple-private carrier would give their
three private side midpoints. Localize and cut by the plane of the triangle
inside the carrier if necessary. This leaves ≤6 old vertices, so their
coefficients vanish. The three vertices and three midpoints are quadratically
independent by the barycentric quadratic basis. At most one further original
vertex lies in the plane. The six nodes together with that point are cubically
independent by cutting with a line through that point avoiding all six nodes,
then using quadratic independence. This contradiction shows that each
multiple-private carrier accounts for at most four equal-parity pairs. On
a centered carrier such private pairs are opposite around the center, so
they are disjoint and likewise number at most four.

## Reserving colors

Let M count carriers, b count centered carriers, and e,s count empty and
singleton vertex parities among the 16 colors. A relative-interior site's
parity occurs only on its carrier, by the midpoint rule. Distinct carriers
therefore reserve disjoint relative-interior colors. A center's color is
empty among vertices and occurs nowhere else among all sites, since taking
a midpoint would otherwise give it a second private site.

If q in the relative interior of a multiple-private carrier has the same
color as two vertices x,y, consider the triangle x,y,q. In the noncollinear
case its six quadratic nodes are lattice sites. Their plane contains two
to four old vertices. If there are four old vertices include also a seventh
node by choosing either extra old vertex. This gives planar cubic rank at
least three more than the planar old count. Cutting away the plane leaves
at most seven old vertices, contradicting localization.

In the collinear case the chord endpoints x,y have at least three intervening
lattice sites because each vector to q is even. Two intervening sites give
two extra rows, by independence of four points on a line at degree three
and localization. Explicitly a form vanishing on the line but on no off-line
old vertex cuts away all off-line coefficients by the quadratic test.
Any additional off-line nonvertex site z gives a third extra row when the
carrier has ≤8 vertices, by cutting away the line and leaving ≤6 old and z.
For a nine its quadrilateral midpoint m is necessarily off the line, since
the chord's open segment through q lies in relative interior. The product
of H with a form vanishing on the line but not at m eliminates m directly.
Thus the only possible case has all nonvertices on the chord. Its first
primitive step from x has parity different from both endpoints. Any vertex
of that parity lies on the carrier, and its midpoint with the step would
force that vertex onto the chord, impossible. This supplies an empty color.

If every relative-interior site has singleton color, take one such q with
matching vertex x. Repeatedly halve the displacement from x while it is
integrally divisible by two. All intervening sites are in relative interior,
and the last one has color different from x. Thus two singleton colors are
reserved. In particular b≤e and 2M≤2e+s.

## Closing the count without a table

Write D for the number of equal-parity vertex pairs and H₀ for those with
nonprivate midpoint. Each such pair is the endpoints of an edge in at least
three centered carriers. Two carriers share at most three counted edges.
Otherwise their common ridge is a quadrilateral with all four edge pairs
of equal parity, giving an integral diagonal midpoint with exactly two
carriers. Double counting incidences with carrier pairs gives
H₀≤binom(b,2), because each edge uses at least three such pairs. Hence

    D ≤ 4M + binom(b,2).

For k≥3 and T=k(k+1)/2, the integral inequality binom(n,2)≥kn−T, with
the exact corrections at n=0,1, gives

    D ≥ 33k − 16T + Te + (T−k)s.

These imply e=M and s≤1. Here are explicit finite inequalities for checking
that step. If e≥M+1 or e=M and s≥2, the lower bound is at least
33k+(M−15)T, since T≥2k. If e≤M−1 then s≥2(M−e) and b≤M−1. The lower
bound is at least 33k+(M−15)T−2k. Choose k=3 for 0≤M≤7, k=4 for M=8,
k=5 for 9≤M≤14, k=6 for 15≤M≤16. Respectively subtract 4M+binom(M,2)
or 4M+binom(M−1,2). Both differences are positive. Each is a concave
quadratic in M on each range, so checking endpoints suffices, with M≥1
in the second case.

All empty colors are now reserved. On each counted nonprivate edge take the
first primitive step r from one endpoint. Its color differs from the two
endpoints because the total number of primitive steps is even. Its color
is occupied by a vertex. Otherwise it is the color of some reserved interior
site, whose carrier must contain r and hence the edge. Such a carrier is
centered and its center's color occurs nowhere else. For a matching vertex
w the midpoint (r+w)/2 is integral and its minimal face contains the edge
and w, hence has dimension ≥2. It is private and equals its carrier's center.
This charges the incidence of that center with w. At fixed center w determines
r by reflection, so different edges charge different incidences, none of
which are used by privately opposite original vertices.

Write D_b for the number of privately centered vertex pairs. There are at
most eight vertices per centered carrier, giving

    2D_b + H₀ ≤ 8b,
    D ≤ 4(M−b) + D_b + H₀ ≤ 4M + M(M−1)/4.

For M≤10 the lower bound with k=3 gives D≥3+6M, too large. For 9≤M≤16
the bound with k=5 gives D≥15M−75, again too large. Concavity gives each
comparison from its two endpoints. This excludes 33.

Only the rank-three caps and corner-and-pair classification were imported
above. A shorter formalization could work directly over sufficiently large
good primes and preserve all rational incidences and nonvanishing tests.
