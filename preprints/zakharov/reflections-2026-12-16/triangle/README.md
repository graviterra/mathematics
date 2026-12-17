# Forty-two points with fourteen independent shape parameters

Above each vertex of a triangle put six points. Above each edge midpoint put eight. Each side carries twenty points. A violation of the unit condition anywhere must already be visible over a **single side**.

There are fifteen independently adjustable gaps. After fixing scale, fourteen independent ratios distinguish configurations up to arbitrary invertible affine transformations on an explicit region. Each example is inclusion-maximal. Adding a rational point anywhere in five dimensions breaks the unit condition, even when it projects outside the triangle. A larger configuration built differently remains possible.

[Lean construction](../lean/TetraStereo/Combinatorics/TernaryFifteen.lean) · [Kernel replay](../evidence/fifteen-replay.log) · [Written proof against all extensions](COVER.md) · [Rigidity of a related arrangement](SHIFT.md) · [Checks](verify.py) · [Outputs](verify.log)

## Coordinates

Use two coordinates for the triangle in the form of three integers summing to 2. Drop the last coordinate. Use (x,y,H) in the remaining directions. Signs are chosen independently.

* At each vertex 2eᵢ put the four points (±1,±1,0) and the two points (0,0,±gᵢ). Call a six-point group **Q**.
* At each midpoint eⱼ+eₖ put four pairs. Their (x,y) positions are (1,0), (−1,0), (0,1), (0,−1). Each pair has heights ±h, with a separate h for each position at **each** midpoint. Call an eight-point group **P**.

All fifteen parameters can independently be any positive rational numbers. The Lean file uses the first two barycentric entries minus one and puts x and y first. It allows any nonzero integral parameters. Clear denominators in H to deduce the rational statement.

## Why every attempted violation lives on an edge

A forbidden comparison expresses a point as both a positive rational average of at least two distinct labels and an integer affine combination of the same labels. Its three barycentric entries are nonnegative integers with sum two. At least one must vanish. Positivity forces all participating points onto that side.

On that side let L be another barycentric entry minus one. In (x,y,L) the projected points are the eight sign triples and six signed axes. The corners have height zero and each signed axis has two opposite nonzero heights. The integer affine combination has odd sum in those three coordinates. Some coordinate therefore reaches +1 or −1. Every participating label attains that extreme. On this cube face, with absolute axis height g, each of the other two coordinates u has both gu+H and gu−H in {−g,g}. An integer affine combination of two possible values that is also an average must be at an endpoint. Consequently both remaining coordinates and H are fixed, a contradiction.

[Side.unit](../lean/TetraStereo/Combinatorics/TernaryFifteen.lean) proves this directly for all assignments. No historical priority is claimed.

## Recovering the fourteen ratios

Rescale H so the smallest half-gap is one. Put the remaining fourteen in a fixed order

    2 < r₁ < r₂ < … < r₁₄ < 2r₁.

An invertible affine map preserves ratios of lengths of parallel segments. For any two nonvertical parallel chords a nonzero projected coordinate compares integer differences of absolute value one or two. Their longer-to-shorter ratio cannot exceed two. The only vertical chords are the fifteen pairs. Among them the ratios above two are exactly the fourteen displayed numbers. Thus they can be read from the unlabelled configuration itself. Distinct rational tuples in this region give affinely inequivalent examples.

This test also distinguishes some examples from every member of the [seven-gap family A](../odd/README.md). Six ratios to a common reference gap in A generate a multiplicative group of rank at most six. All its ratios above two lie in that group. For our example divide each of the primes 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167 by 40. The fourteen ratios are multiplicatively independent since each has a prime factor absent from all the others.

## A broader question

A and this triangle both have three groups P and three groups Q. In A the three Q sites are a common translate of the three P sites. Here the P sites are the midpoints of the Q triangle. The translation is forced up to triangle symmetry in the first model. In the second model the edge restriction permits all twelve midpoint gaps to vary separately. No classification of arbitrary arrangements of six such groups is assumed.
