# Four short readings force the full lattice

A **ternary reading** is a rational affine function taking only the values $-1,0,1$ on the labels of a rational unit configuration. Independence refers to linear parts. A binary reading takes two distinct values and can be normalized to a ternary reading. Unit means that on no subset of two or more labels is a strictly positive rational average also an integer affine combination on that subset.

**Theorem.** Suppose a rational unit configuration in dimension five has at least 43 labels. In *every* system of four independent ternary readings, the joint image generates the entire integer affine lattice $\mathbb Z^4$. The fifth coordinate can take arbitrary rational values. There is no binary reading if four independent ternary readings exist.

A [sharper section theorem](TWENTY.md) gives an exact maximum of 20 in dimension four with three independent ternary readings. In particular a binary reading together with three more independent ternary readings in dimension five permits at most 40 labels. We keep the original 21-point estimate below to make the dependencies of the full-lattice argument clear.

Two consequences for the unrestricted problem are useful.

* A 43-point configuration with a binary reading can have ternary rank at most three. Thus its directions of width at most two cannot span even a four-dimensional space.
* If the ternary rank is exactly four, choose any four independent readings. In this basis the linear parts of **all** ternary readings form a totally unimodular matrix. There are at most ten nonconstant readings up to sign. Indeed every reading is an affine combination of the four. Its coefficients are integral by the full-lattice assertion. Any basis change has determinant $\pm1$ for the same reason. Complete each minor by coordinate rows and use the [totally unimodular counting argument](../center/READINGS.md#counting-directions) in rank four. In the absence of a binary reading the constant term is forced.

The statement about binary readings follows by including one in a basis of four, sending its values to $\pm1$ and observing that the image lattice would be proper. Equivalently, a binary reading splits the labels between two four-flats. Three further independent ternary readings on them allow [at most 21 points each](THREE.md).

This is a written theorem with finite integer checks. It combines a [four-dimensional bound with one free rational coordinate](THREE.md) and a [count on the even four-cube](EVEN.md). The exact unrestricted maximum in dimension five remains open.

## Proof

Suppose the projected lattice is proper. The joint image has full affine span since a lower-dimensional image would put the original configuration in a four-flat, where unrestricted unit configurations have at most 33 labels by the [earlier kernel-checked bound](https://github.com/graviterra/mathematics/tree/e6fd4bffee59e2d806eb7732c8f4ee22ed4501df/preprints/zakharov/endpoint-2026-12-16). Some nontrivial affine congruence modulo a prime holds on the projection. Indeed a prime dividing the determinant of a basis of the difference lattice gives a nonzero row annihilating that lattice modulo the prime.

Write $r$ for the number of active coordinates. A projected point, line, plane or three-flat has capacity $2,4,9,21$ respectively. Its inverse image has dimension larger by one. For the three-flat retain three independent projected coordinates and apply [the three-reading theorem](THREE.md). The lower-dimensional capacities are as in [Peng and Wu, Lemma 2.1](https://doi.org/10.5281/zenodo.25066650).

For an odd prime and $r\le3$, fixing $r-1$ active coordinates determines the last one if it exists. This gives the bounds $21,3\cdot9,9\cdot4$ respectively. For $r=4$ and $p\ge5$, the [fourth moment estimate](../center/README.md#3-a-counting-barrier-at-43) gives at most 19 projected sites. Indeed Fourier inversion and Hölder bound the number of representations by the additive energy of $\{-1,0,1\}$, namely $1+4+9+4+1$. Each site carries at most two labels.

For $r=4$ and $p=3$ reflect coordinates so the congruence is on the sum. The zero residue allows level 0 of capacity 21 and levels $\pm3$ of four projected sites each, so at most 37 labels. For a nonzero residue take the levels $-2,1,4$. The last two have capacities 21 and 2. Adding one to each coordinate on the first level gives four doubled-simplex vertices and their six edge midpoints. If $F$ labels project to the vertices and $D$ to midpoints, the six edge lines give $3F+D\le24$ and $D\le12$. Thus $F+D\le16$, for a total of at most 39.

At the prime two a single active coordinate permits at most two three-flats, giving 42. With two active coordinates and odd sum, the four possible ordered pairs give at most $4\cdot9$. With even sum use the three levels of half the sum. The two outer levels fix both active coordinates, giving at most $2\cdot9+21=39$.

With three active coordinates and odd sum use the [three-coordinate cube bound](../plane/CLASSIFICATION.md). With four and odd sum use the [odd four-cube bound](../odd/README.md). Both allow arbitrary rational remaining coordinates and give 42.

With three active coordinates and even sum, their possible values are zero and the twelve signed permutations of $(1,1,0)$. The four planes with normal $(1,\pm1,\pm1)$ through zero each have capacity 21, since in four projected coordinates the unused coordinate is free. Each nonzero site belongs to two of these planes, and zero to four. Hence twice the total is at most 84.

The one remaining case is the [even four-cube](EVEN.md), which also has capacity 42. This exhausts the prime congruences.

## Replay

The two checks introduced here use only Python 3.10 or later with assertions enabled. The earlier upper bounds are inputs, with their own checks.

~~~bash
set -eo pipefail
for f in check_width check_even check_diagonal check_twenty; do
  python3 -B "$f.py" | diff - "$f.log"
done
~~~
