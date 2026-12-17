# Three ways to reach 42 over the odd four-cube

**The maximum is exactly 42** for rational unit configurations in dimension five admitting a rational affine projection of rank four onto a subset of the forty odd-sum points of $\{-1,0,1\}^4$. Projection onto all forty is not required. Above each occupied point the fifth coordinate can be any rational number, subject to the unit condition. A line holds at most two labels. A population pattern says which sites carry zero, one or two.

**At the maximum just three population patterns occur**, up to permuting and independently reversing the four coordinates. The height assignments can also be described. After adding an affine function of the projected coordinates and rescaling height by a common nonzero rational, six independent ratios remain in one case, none in the second and one in the third. These dimensions refer to a fixed, normalized projection. Further finite identifications by site symmetries are allowed.

| Pattern | Doubles | Singles | Empty sites | Free height ratios |
|---|---:|---:|---:|---:|
| A | 15 | 12 | 13 | 6 |
| B | 6 | 30 | 4 | 0 |
| C | 6 | 30 | 4 | 1 |

The bases and heights are explicit in [witnesses.json](witnesses.json). The two six-double patterns differ in how the four holes are placed. This is a classification of lifts in the specified projection. It does not classify all configurations in five dimensions. No claim of historical priority is intended.

The [project's version of Edel's 42-point example](SPACES.md#locating-the-edel-example) is a member of A with half-gaps 1, 1, 1, 1, 2, 2, 2. Families A, B and C [remain distinct after forgetting the projection](SPACES.md#the-three-families-are-disjoint-even-without-a-projection). Count the directions containing exactly sixteen parallel chords. The answers are zero, three and two respectively.

## A sharp example you can vary

Write a point as $(x,y,z,t,H)$. Pick seven positive rational numbers, one for each of the six signed x, y and z axes and one for the negative t axis. Call them the half-gaps.

* Take the eight corners $(\pm1,\pm1,\pm1,0)$ and the four sites $(\pm1,\pm1,0,-1)$, each at height zero.
* Take both heights at the seven signed axes just described, plus and minus their own half-gap.
* At each of the eight sites $(\pm1,0,\pm1,1)$ and $(0,\pm1,\pm1,1)$ take the two heights of the signed x or y axis indicated by that site.

This gives $12+14+16=42$. [Lean checks the base and the equal-gap lift](../lean/TetraStereo/Combinatorics/TernaryWitness.lean) and [all seven independent nonzero integral half-gaps](../lean/TetraStereo/Combinatorics/TernarySeven.lean). For rational gaps, clear the common denominator of H. An invertible rational change of coordinates preserves both sides of the unit test.

Here is why the apparent freedom persists. In a forbidden comparison the projected mean is integral with odd coordinate sum. One coordinate is fixed at a sign on every participating label. If that coordinate is x or y, all nonzero heights in the comparison have the same absolute value. If z or t is fixed at a sign, the other one has at most two possible values there and is fixed too. The case $t=1$ then fixes both x and y using the two binary readings $x+y,x-y$. In the other cases the nonzero heights come from one z or t axis. Consequently the comparison can always be rescaled back to the equal-gap test.

**Infinitely many of these configurations remain different after forgetting the projection.** An affine map preserves ratios of lengths on parallel segments. If a pair of parallel chords is nonvertical, a nonzero projected coordinate compares two differences with absolute values one or two. Its length ratio is at most two, longer divided by shorter. Every ratio above two therefore comes from vertical chords. Choose half-gaps $1<r_1<\cdots<r_6$ together with the gap one, with $2<r_1$ and $r_6<2r_1$. The six distinct ratios above two recover precisely the six $r_i$. This gives a six-parameter set of pairwise affinely inequivalent rational examples.

## How a local choice fails globally

Every projected zero-mean comparison at a signed axis gives a circulation in a directed graph on four vertices. Heights around its cycles must lie on one arithmetic progression after adjusting for their lengths. A triple belongs to three signed links. Its height must be the same number in all three. A mask can pass all eight local tests yet force incompatible equations for this shared height.

1. The [cycle criterion](HEIGHTS.md) gives a necessary and sufficient test on actual rational heights. The proof handles negative coefficients on a support by first adding a large positive circulation.
2. The [population screen](DOUBLED_SITES.md) supplies the inexpensive upper-mask test used in the enumeration. The [mask enumeration](ENUMERATION.md) covers every population with 43 and with 42 labels. [Eight doubled axes](EIGHT.md) have a short separate obstruction.
3. The [simultaneous height argument](GAUGES.md) enumerates the possible cycle sums in each link and then enforces consistency across links by integer elimination. This rejects all **22,315** candidate orbits at 43 and all but **three of 224,229** at 42. [43 replay](project.log) · [42 replay](extremal.log)
4. For the surviving patterns the [height-space calculation](SPACES.md) proves existence and determines the full continuous freedom. The [three displayed examples](witnesses.json) have mutually distinct affine fingerprints and differ from all 54 earlier cube templates and the coordinates in the project's [Edel construction](../lean/TetraStereo/ZakharovEdel.lean). [Check](compare.py) · [Output](compare.log)

The upper bounds and the classifications combine written arguments with exact integer calculations. Lean additionally checks [several tight cycle identities and the direct pair–triangle obstruction](../lean/TetraStereo/Combinatorics/TernaryCycles.lean). The complete enumeration has not been verified in Lean.

## Reproduce

Run from this directory using Python 3.10 or later with assertions enabled and GCC with C11 support. All scripts use the standard library. The full equality replay takes substantially longer than the 43-label check. The programs compile a small standalone enumerator in a temporary directory. They do not invoke Lean.

~~~bash
set -eo pipefail
for test in project extremal check_space compare directions; do
  python3 -B "$test.py" | diff - "$test.log"
done
~~~

The independent [doubles-first screen](check_doubles.py) and [mixed-sum tests](check_mixed.py) also have logs named after their scripts. The [mixed twenty-point theorem](MIXED_TWENTY.md) shows that twenty parallel chords over a specified four-dimensional configuration cannot be extended past forty points. Its hypotheses differ from the forty-site projection studied here.

