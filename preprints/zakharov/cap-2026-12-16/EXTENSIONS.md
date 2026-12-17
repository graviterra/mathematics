# What a larger set would have to change

The [eight layouts](README.md) solve a problem with two restrictions. Here we drop the cap restriction in both tests. The first test also drops the coordinate restriction for the additional point.

## No rational point can be added

Each of the six affine types [covers every residue target using exactly p−1 terms](SATURATION.md), for every sufficiently large prime p. This excludes a distinct rational point anywhere in five dimensions. The proof works for a larger family in which the two locations along each axis can vary independently.

Consequently, **no 43-point rational unit set can contain 42 points that admit the two conditions**, even after an arbitrary invertible rational affine change of coordinates on those 42. For a ternary 43-point set, deleting any one point must therefore leave a triple with integral centroid. In particular the triples have no common vertex. This conclusion uses the classification and the covering proof together.

## Even five deletions do not suffice in the grid

**A ternary unit set of size 43 can share at most 36 sites with any one of the eight layouts**, in any signed coordinate orientation. No restriction on triples is used in this calculation. A single exchange of an old point for a new grid point cannot even keep size 42.

Fix a layout X. Test the 370 distinct three-dimensional sections described by choosing three free coordinates in their natural order and making each remaining coordinate a constant or a signed copy of an earlier free coordinate. All 27 sites in each such section are affinely identified with the three-cube. Any subset of a unit set in the section must pass the [three-dimensional table](census.py).

Suppose we delete d points and add d+1, with 0 ≤ d ≤ 5. Each new site must pass every section when added alone to the retained points. For a chosen new site, start with no deletions. Whenever a section fails, at least one remaining old point of that section must be deleted. Branch on all of them. Stop at the deletion budget or when all sections pass. At this last step include every superset of deletions within budget, since deleting more cannot spoil a passing section. Already visited deletion sets need not be processed again.

Collect the eligible new sites for each deletion set. If fewer than d+1 survive, this set is impossible. Otherwise test every joint choice of d+1 sites on every section meeting a new site. No joint choice passes. Across all eight layouts only 3,160 choices at d=4 and 113,508 at d=5 needed this last test. At d=0 or d=1 even one eligible new site is impossible.

[Checker](extension42.py) · [Counts](extension42.log). Run the full replay in the [parent guide](README.md#replay). This is a finite calculation with a written justification. It leaves open configurations with smaller overlap and rational points outside the grid when some old points are removed.
