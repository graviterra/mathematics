# Nineteen parallel chords force at most forty labels over the ternary four-cube

Let a finite rational unit configuration in five dimensions project by a rank-four rational affine map into the grid $T=\{-1,0,1\}^4$. If **at least nineteen fibers contain two labels**, the configuration has at most **forty labels**. No restriction is placed on the rational heights of the endpoints. The projection hypothesis applies to every label, including singletons. In particular a 43-point ternary configuration has at most eighteen doubled fibers in each coordinate direction.

## What Lean checks

In [TernaryPadded.lean](../lean/TetraStereo/Combinatorics/TernaryPadded.lean), **prescribed_sum** proves the freedom to choose the sum from p−1 pairs. **one_extra** applies it with an additional fixed point in the prime field. **padded_obstruction** proves the two- and four-term test below for integer configurations in any dimension. In fact the extra label must be an endpoint of each of the four specified chords. Repeated choices are allowed. [Build](../evidence/TernaryPadded.log) · [Kernel replay](../evidence/padded-replay.log)

For rational configurations, append an independent rational height to the four projected coordinates and clear its denominators. This invertible affine change preserves the unit condition and keeps every projected coordinate unchanged. The coordinate change, the exhaustive census and the final count here are written or computational steps.

## Collapse the chords

A unit configuration forbids a strictly positive rational average on any support of at least two labels from equaling an integer affine combination on that support. Three collinear labels already violate this condition. Give half the weight to the middle label and split the rest between the extremes to reproduce it. Thus a fiber contains at most two labels. Write $D$ for the set of doubled sites and use a complementary rational coordinate for height.

A rational unit configuration has no nonconstant zero sum of length $p$ modulo $p$ for all sufficiently large primes $p$, allowing repetitions. See the [large-prime argument](../odd/MIXED_TWENTY.md#consequences-over-the-rationals). Conversely, if positive weights $w$ and integer affine coefficients $z$ give the same point, take a common denominator $m$ of $w$ and write $p=km+r$ with $0\le r<m$. The counts $kmw+rz$ are positive integers for all sufficiently large $p$, sum to $p$ and give $p$ times the common point.

For large primes each doubled slot offers two distinct heights modulo $p$. Adding a two-element set to a nonempty proper subset of the prime field increases its size by at least one, since translation by a nonzero difference generates the field. Thus $p-1$ independently chosen endpoints suffice to prescribe the height sum, even when the same chord occurs repeatedly. Any nonconstant projected zero sum of length $p$ using at least $p-1$ doubled slots therefore lifts to a forbidden zero sum. In particular $D$ must itself be unit. This is the [doubled-site argument](../odd/DOUBLED_SITES.md#doubles-first) without an odd-sum assumption.

## One pair and four terms

For $q\in T\setminus D$, look for $u\in T$ satisfying

$$
2u\in D+D,\qquad 5u-q\in D+D+D+D.
$$

If $q$ is occupied, use it once, the four witnesses once each, and the witnessing pair $(p-5)/2$ times. These $p$ projections add to $pu$ for every odd prime $p\ge5$. The word is nonconstant because $q$ lies outside $D$. All other slots are doubled, so the height argument excludes $q$.

By the [four-dimensional bound](FOUR.md), $|D|\le20$. The [census](census.py) supplies the [orbit representatives](orbits.json) for the only two sizes needed here. Signed coordinate permutations preserve the test. The [checker](chords19.py) forms both sumsets exactly, tries all 81 possible centers and reports the outside sites it cannot exclude.

| Doubled sites | Oriented sets | Orbits with 0 sites left | With 1 | With 2 | Label bound |
|---:|---:|---:|---:|---:|---:|
| 19 | 3,536 | 10 | 10 | 4 | 38 + 2 |
| 20 | 68 | 3 | 0 | 0 | 40 + 0 |

Each site left over carries at most one label. The table gives an upper bound regardless of whether the survivors can coexist. Forty is attained by taking the product of a [twenty-point example](FOUR.md) with $\{0,1\}$. A positive average equal to an integer affine combination must have integer last coordinate, forcing its whole support into one copy.

The calculation uses only standard Python and the adjacent JSON file. It checks orbit sizes and disjointness. Exhaustiveness comes from the [separate census](census.log). In the [replay log](chords19.log), site indices start at zero in lexicographic order with −1 before 0 before 1. From this directory run

~~~bash
env -u PYTHONPATH python3 -B chords19.py | diff - chords19.log
~~~
