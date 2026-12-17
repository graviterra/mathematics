# Reproduction and limits

[Focused build](evidence/TernaryPadded.log) · [Chord replay](evidence/padded-replay.log) · [Triangle build](evidence/TernaryFifteen.log) · [Target plan](lean/plan.log) · [Triangle replay](evidence/fifteen-replay.log) · [First 47 modules](evidence/delta.log) · [Matching proof scope](proof/MATCHING.md)

The target is TetraStereo.Combinatorics.TernaryJoint on Lean 4.28.0. The 52 ternary modules contain 179 declarations with kernel-only checks. The remaining 483 sources and compiled objects matched the [previously replayed endpoint closure](https://github.com/graviterra/mathematics/blob/e6fd4bffee59e2d806eb7732c8f4ee22ed4501df/preprints/zakharov/endpoint-2026-12-16/REPLAY.md) byte for byte. The final focused build was limited to 4 GiB in aggregate. The independent kernel replay covered the [first 47 additions](evidence/additions.txt) under a 5 GiB aggregate limit followed by the [triangle](evidence/fifteen-replay.log), [padded chord](evidence/padded-replay.log), [rank-four count](evidence/31-replay.log), [restricted rank-five count](evidence/114-replay.log) and [joint reflection](evidence/joint-replay.log) modules individually under 4 GiB. These runs used zero swap. No umbrella build ran.
## Simultaneous reflections

[Focused build](evidence/TernaryJoint.log) · [Kernel replay](evidence/joint-replay.log) · [Scope and proof dependencies](reflections/README.md). The graph computations, price tables and geometry supply external premises to the formal arithmetic. Replay the two graph searches, lifted and split cases, exterior prices, the tetrahedron tests and the exploratory shared-site calculation with assertions enabled.

~~~sh
set -eo pipefail
unset PYTHONPATH
for t in reflections/isoreflect reflections/isoaudit reflections/conflict_drop reflections/split_layers reflections/exterior_prices reflections/dense_prices reflections/tetra_exterior reflections/sixth proof/AB/check_tetra investigation/prices_bc; do
    python3 -B "$t.py" | diff - "$t.log"
done
~~~


## The four-dimensional calculation

The [arithmetic for 31](frontier/THIRTYONE.md) and the [consequence for five dimensions](frontier/FIVE114.md) have separate [first](evidence/TernaryThirtyOne.log) and [second](evidence/TernaryFrontier.log) build logs. Both sets of geometric inputs remain outside Lean. The following checks run the independent arithmetic enumeration, the cap calculation in the singleton case and three investigative tables. Use Python 3.10 or later with assertions enabled, from the extracted root.

~~~sh
set -eo pipefail
unset PYTHONPATH
for t in frontier/check31 frontier/check_carriers investigation/private4 investigation/private5 investigation/saturated5; do
    python3 -B "$t.py" | diff - "$t.log"
done
~~~

The new statements were reviewed against the written proof. A private-contact case required a repair when the fixed point was itself shared by two faces. The corrected [argument](proof/slots.md#local-restriction-on-private-contacts) uses the difference of two displacement vectors to recover a forbidden lattice point. The written proof and its inherited inputs remain subject to independent review. The [numerical certificate](proof/weighted/parallel.md) takes geometric estimates as inputs. A review corrected a distinction between raw and refined identifiers in Section 1 of [the stronger midpoint note](proof/weighted/stronger-weights.md). The extracted sources were compared with the versions used for the build, including the root and orbit proofs.

## Layers, arbitrary heights and circulations

Lean proves the [chord identities](center/CHORDS19.md) for integer configurations. The new upper bounds use written arguments and independently replayable finite calculations. The [census](center/LAYERS.md) is the input to the [cover check](center/BOUND.md), the [reading histograms](center/PROFILES.md), the [chord count](center/CHORDS19.md), the [flow argument](center/STARS.md) and the [free-height bound](width/TWENTY.md). The planar and spatial inputs include Peng and Wu, Lemma 2.1, as described in the [prism note](plane/PRISM.md).

Use Python 3.10 or later with NumPy and assertions enabled. Run from the extracted root. These checks require no mathematical optimizer and do not start Lean.

~~~bash
set -eo pipefail
unset PYTHONPATH
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B center/census.py | diff - center/census.log
sed -n '/^{/,$p' center/census.log | cmp - center/orbits.json
for test in center/verify_layers center/profiles center/chords19 center/odd_three center/transverse center/bound center/flow center/stars width/check_width width/check_even width/check_diagonal width/check_twenty; do
  python3 -B "$test.py" | diff - "$test.log"
done
~~~

The sign of the first row matters in the four-row minors used for the star normals. The generalized helper includes that factor explicitly. The 125-normal enumeration in the earlier proof uses only zeros and ones in the first row. For the free-height calculation, the symmetry reflects height alone, sending the two slopes to their negatives in reverse order. Both width checkers also test the induced bijection of the actual point sets for each discarded chart.

## The center, the four-dimensional maximum and the triangle

Lean verifies the 42-point triangle construction for nonzero integral gaps. The four-dimensional and five-dimensional grid upper bounds, affine invariants, coverage and extension arguments are written proofs. The following nine checks replay their finite calculations and controls. See [the four-dimensional argument](center/FOUR.md), [the center reduction](center/README.md), [the full-lattice proof](center/FULL.md), [the simultaneous reading bound](center/READINGS.md), [odd-site enumeration](odd5/README.md), [height trade](triangle/COVER.md) and [families B and C](odd/SATURATED_BC.md). The centered proof also uses the earlier three- and four-coordinate results below.

Run from the root of the extraction, with Python 3.10 or later, assertions enabled, NumPy and GCC. The odd-site enumeration uses little-endian x86-64 with BMI2 and POPCNT. The following block does not invoke Lean.

~~~bash
set -eo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for test in center/half center/cosets center/diagonal center/twenty center/covers center/directions odd/check_saturated triangle/verify odd5/check; do
  python3 -B "$test.py" | diff - "$test.log"
done
~~~

## Odd four-cube and proposed general bound

The [odd four-cube guide](odd/README.md) gives the proof boundaries for the 42-point construction, 43-label obstruction and classification of all assignments at equality. The first mask is certified for arbitrary nonzero integral half-gaps by Lean. The two other masks have direct cycle certificates. The upper and equality calculations use exact enumeration. The equality replay visits all 224,229 candidate orbits and is the longest test below. Use Python 3.10 or later with assertions enabled and GCC. No external Python dependencies are needed for these checks.

~~~bash
set -eo pipefail
for test in project extremal check_space compare directions check_mixed check_doubles; do
  python3 -B "odd/$test.py" | diff - "odd/$test.log"
done
python3 -B proof/AB/check_tetra.py | diff - proof/AB/check_tetra.log
~~~

The [121 deduction](proof/BOUND121.md) includes a geometric proof and depends on earlier written results. The arithmetic inconsistency is conditional in Lean. Neither the finite enumeration nor the full geometric bridge has been kernel verified.

## Projection results

The cube classification, signature counts and extension results are written arguments and finite computations. Lean checks the [independent-height construction](evidence/TernaryCube.log), [all triangular colorings](evidence/TernaryTriangle.log) and the general implication from sparse prime coverage to a small failed extension. The [odd-modulus covering schedules](plane/SATURATION.md) and the [direct certificate procedure](plane/OBSTRUCTION.md) remain written work. The [planar note](plane/README.md) marks where the formal proof stops. Lean proves the one-direction equivalence and optimum, and the polynomial criterion for the two-direction argument. The [prism theorem](plane/PRISM.md), [signed classification](plane/SIGNED.md), [extension bounds](plane/TWENTY.md), [midpoint consequence](plane/MIDPOINTS.md) and geometric derivation of the [115 hypotheses](proof/weighted/parallel.md) are written proofs. The independent small tests can be run in seconds.

~~~bash
set -eo pipefail
for test in affine templates extension cores cover obstruction plane prism signed; do
  python3 -B "plane/check_${test}.py" | diff - "plane/check_${test}.log"
done
~~~

## Focused mathematical searches

The lower-bound screens are separate from the upper-bound proof. All four lower18 tests were replayed here. The three earlier tests and logs are retained for the preceding reductions. The middle-eight replay uses NumPy. The others use the Python standard library. Run with assertions enabled, from the directory containing this file.

~~~bash
set -eo pipefail
python3 -B lower16/middle_nine.py | diff - evidence/nine.log
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B lower17/middle_eight.py nextphase/note/ten.json | diff - lower17/replay.log
python3 -B lower17/missing_corners.py | diff - lower17/missing_corners.log
(cd lower18 && for test in cube doubled distant remaining; do python3 -B "$test.py" | diff - "$test.log"; done)
~~~

The [five exceptional types](lower17/replay.log) arise from 8,387 middle-layer masks across the twelve bounded models. The [missing-corner counts](lower17/missing_corners.log) cover 211,455 compatible input triples before side checks. Neither calculation rules out all 43-point configurations.

## Reproduce the focused Lean result

Use Linux, Bash, Git, Python 3.11 or newer, user systemd, cgroup memory controls and the pinned Lean toolchain. Set `CACHE_ROOT` to a checkout with matching Lake files, toolchain and compiled Mathlib dependencies. Check the archive contents and inspect the plan first.

```bash
sha256sum -c SHA256SUMS
bash lean/replay.sh "$CACHE_ROOT"
```

To build the focused target and replay it in a fresh directory, run the following from the same extracted directory.

```bash
set -euo pipefail
log=$(mktemp)
bash lean/replay.sh "$CACHE_ROOT" --run | tee "$log"
project=$(sed -n '1s/^Isolated directory //p' "$log")
bash lean/recheck.sh "$project"
```
