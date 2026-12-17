# Why 45 points become 42

**An ordinary cap in five dimensions over the field of three elements can have 45 points. Require its representatives in the ternary grid to pass the empty-simplex subset test and the maximum is exactly 42.** There are eight winning layouts up to signed coordinate permutations and **six types** up to invertible real affine maps. Integral affine maps of determinant ±1 give the same six types.

[Eight coordinate lists](layouts.txt) · [Short check of the six types](distinctions.py) · [Verification log](replay.log) · [Replay](#replay) · [A separate bound with two free coordinates](CROSS42.md)

This computer-assisted proof uses published cap classifications and exact integer checks. The lower construction has a [Lean proof of the unit condition](https://github.com/graviterra/mathematics/blob/ced680f915d7ecca56cad20c0e8e52c4fd786757/preprints/zakharov/reflections-2026-12-16/lean/TetraStereo/Combinatorics/TernaryWitness.lean). The upper bound and classification here have not been formalized in Lean.

**[A 43rd point cannot be added anywhere in rational five-space](EXTENSIONS.md)** to any of these eight layouts. Within the ternary grid a larger unit set must drop at least six old sites, even when triples are allowed. A larger configuration could avoid all eight layouts.

## What the result covers

A *unit set* allows no strictly positive rational average on a subset of at least two distinct points to equal an integer affine combination on the same subset. Integer coefficients sum to one and can be negative or zero. Subsets inherit this property and invertible rational affine maps preserve it. Every point must be a vertex. For example, if one point is the average of four others, averaging all five gives that point again and violates the test.

We require that

1. five independent rational affine coordinates on the points read only −1, 0 or 1,
2. no three distinct points have coordinate sum divisible by three in all five positions.

Condition 2 says that reducing the points modulo three gives a *cap*. Each residue vector has a unique representative in the grid, and each line over this field consists of three points of sum zero.

Thus **any 43-point unit set in the ternary grid must contain a triple with integral centroid**. This holds in every such coordinate system. The centroid need not be a selected point. The three vertices (1,0), (0,1), (−1,−1) have centroid zero, outside their integer affine lattice. Affine independence makes this a unit set. Ruling out such triples in large sets is a separate problem. Rational configurations need not admit five independent ternary coordinates either.

The [unrestricted question about L(5)](https://github.com/graviterra/mathematics/tree/e6fd4bffee59e2d806eb7732c8f4ee22ed4501df/preprints/zakharov/endpoint-2026-12-16) remains open. The kernel-checked interval is 42 through 123.

## How to tell the eight layouts apart

Take each ordered pair of different points and subtract the first point from the second. Count the distinct vectors obtained exactly three times. An invertible affine transformation applies its linear part to every difference, preserving all multiplicities. Signed permutations of coordinates also preserve Euclidean unit distance.

[Coordinates](layouts.txt) come in consecutive blocks of 42 rows, ordered by zero-based frame number. [This check](distinctions.py) takes only the coordinates and the Python standard library.

| Block | Frame | Vectors occurring three times | Unordered unit-distance pairs | Affine type |
|---|---:|---:|---:|---|
| 1 | 3752 | 126 | 12 | A |
| 2 | 3754 | 62 | 28 | B |
| 3 | 3756 | 60 | 0 | C |
| 4 | 3757 | 12 | 16 | D |
| 5 | 3758 | 126 | 0 | A |
| 6 | 3760 | 62 | 16 | B |
| 7 | 3766 | 56 | 0 | E |
| 8 | 3768 | 8 | 16 | F |

One map works twice. Sending (x,y,z,t,h) to (x,−y−z,y,t,h) takes block 5 to 1 and block 6 to 2 in the given row order. Its determinant is one. The two count columns together separate all eight layouts, and the first count alone separates the six types, even over the reals.

## Two finite geometries to consider

[Thackeray, Theorem 6.3](https://arxiv.org/pdf/2206.09719#page=18) puts every cap of size at least 43 inside a 45-cap. At size 42 the alternatives are a 45-cap with three deletions and a single further isomorphism type, Δ686. The 45-cap is unique up to affine equivalence by [Edel, Ferret, Landjev and Storme](https://www.yvesedel.de/Papers/EFLS.pdf).

The [first list](hill.py) is checked to be a cap of size 45. For the [second list](lower.py) the checks cover all 11,480 triples and all 201 possible one-point extensions. No extension is a cap. It therefore represents Δ686. The finite-field changes of coordinates generate candidates. Every candidate is tested again in its integer coordinates, since an affine change modulo three need not preserve the unit test.

| Starting cap | Points removed | Frame orbits | Frames passing slices | Selections passing slices | Unit selections |
|---|---:|---:|---:|---:|---:|
| Hill section | 2 | 41,828,739 | 3,363 | 35,527 | 0 |
| Hill section | 3 | 41,828,739 | 46,803 | 1,135,075 | 0 |
| Δ686 | 0 | 105,649,686 | 3,770 | 3,770 | 8 |

The first row and the 42-point example suffice for the numerical maximum. Any larger unit cap would have a 43-point unit subset. The other rows classify equality. Selections count deletions on each representative, without dividing again by that frame's stabilizer.

## Why every coordinate choice appears

Of the 726 affine functions with nonzero linear part, identify each with its negative. A frame chooses five of the resulting 363 pairs with independent linear parts, in arbitrary order. Signed coordinate permutations preserve the unit test. Precomposing by an affine automorphism of the input cap permutes its points, so one frame per orbit suffices when all deletions are allowed.

[Hill actions](group.py) are obtained by mapping a basis of missing secant directions among the eleven such directions, testing both signs, then checking translated images of the cap. [An independent audit](audit.py) verifies the 720 actions, affine forms, addition table, orbit counts by Burnside's lemma and reported deletions of two points. For Δ686 the [second search](complete42/) finds all 288 automorphisms by the sizes of the levels of five independent readings. Its [audit](complete42/audit42.py) checks the actions and repeats the orbit count.

Both enumerators keep the lexicographically first sorted frame in an orbit. Every prefix must be first too. Otherwise its smaller image, extended by the remaining rows and sorted, gives a smaller full frame. Independence is tested by growing the linear span over the field. The orbit counts include frames rejected by geometry.

## Rejecting a candidate

Fix two coordinates to any values. The remaining three coordinates must form a unit set. The [three-dimensional census](census.py) gives 269,269 permitted subsets of the 27 sites. It tests positive zero relations at the origin and on translated faces, using lattice indices to check signed representations. The [initial sieve](diagonal.py) also uses the planar bound of four from [Peng and Wu, Lemma 2.1](https://zenodo.org/records/25066650/files/egz_rank4_stabilization.pdf#page=3). The table is hereditary. The only rejected masks of at most three sites contain a ternary line, impossible here.

In the [Hill search](projection.cpp) a failing slice must lose at least one of its remaining sites. The recursion branches on all those deletions. Disjoint failing slices require distinct deletions. Passing slices remain valid under deletion. [Pairs](survive.py) and [triples](triples.cpp) are checked exhaustively for retained frames.

For each remaining selection write X for the integer rows. The [main check](interior.py) looks for two certificates on precisely the same retained points.

* For matrices B of five differences from a common retained point, find integral A and positive d with AB = dI. Thus every d times a coordinate vector belongs to the difference lattice. If the multipliers have gcd one, the difference lattice is the whole integer lattice. Zero then has a signed integer affine representation.
* For B formed from five points themselves, verify the same identity. Put t equal to the negative sum of all retained points. If tA is nonnegative, give each retained point weight d and add the entries of tA to the five chosen points. Their weighted sum is zero and all weights are strictly positive.

Together these contradict the unit condition. Numerical inversion and seeded sampling only propose witnesses. The checks use bounded integer entries and exact matrix products. Failure to find a witness never counts as rejection. The [three-deletion check](equality.py) also verifies three explicit cases of a point hidden by four others.

The [complete-cap check](classify.py) can apply the same argument inside a fixed signed coordinate layer. It also checks equal means of multisets of coprime sizes. Their union has a positive average at the common mean, and Bézout's identity on the two lengths gives a signed representation of total mass one.

## Checking the eight winners

For each winner the checker independently considers all 243 possible integer averages q. A coordinate of q equal to ±1 fixes that coordinate on the entire positive support. Discard those coordinates and test zero on the remaining rows. A form nonnegative throughout forces every contributing row into its kernel. A form constant and nonzero modulo some integer excludes a signed affine representation of zero. These two rules leave at most one possible point or a congruence obstruction in every case. This check does not rely on the slice table.

An additional check appends a column of ones to the coordinates and computes the orthogonal projector onto that column space, verifying a scaled Gram inverse by integer multiplication. Its sorted diagonal gives the same six classes.

## Replay

Use Bash, Python 3.10 or later, NumPy, GNU coreutils and a C++20 compiler named g++. The short replay checks the upper bound 42, the lower example and the separate [two-free-coordinate calculation](CROSS42.md). The longer replay also checks the full classification. Temporary tables and executables stay in a fresh directory removed on exit.

~~~bash
python3 -B distinctions.py
python3 -B saturation.py
bash replay.sh
bash replay.sh --equality
~~~

Compare counts with [replay.log](replay.log). NumPy scalar formatting can vary by version. No Lean build runs. The scope of the earlier kernel checks is documented in the [reflection supplement](https://github.com/graviterra/mathematics/blob/ced680f915d7ecca56cad20c0e8e52c4fd786757/preprints/zakharov/reflections-2026-12-16/REPLAY.md).

Graviterra with ChatGPT Astra · 16 December 2026
