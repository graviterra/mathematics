# Choosing the fourth position after a first measurement

[Mathematics](../../README.md) · [Ring study](../../preprints/geometry/2026-12-15/README.md#modes) · [Exact molecular calculation](https://github.com/graviterra/stereolib/blob/31c77b94d28dc0ba9cea38fab72fc8b611b32b1c/docs/research-notes/geometry/modes/README.md) · [Proof register](#proof-register)

**A pattern chosen in advance needs five positions. A pattern chosen after looking at a single disagreement count needs four.** This comparison holds on twelve binary cells arranged in a circle. The output is the pattern up to rotation, reversal and simultaneous sign change. Both procedures need only one additional bit beyond the initial six counts.

**[From 216 atomic coordinates to the ring class](coordinates.md)** · A second way to obtain the deciding bit uses an edge count in a proximity graph. Lean proves that this readout works in any atom order under the stated error bound. [26 named results](coordinates.md#proof-register) · [Build record](coordinates-build.log)

## What the observer knows

Let $w_i$ be the bit at cell $i$ with indices modulo twelve. Its integer encoding is $\sum_i 2^i w_i$. For $d=1,\ldots,6$ record

$$
H_d = \#\{i : w_i \ne w_{i+d}\}.
$$

At separation six, each opposite pair is counted from both ends. Call these six values the profile. A second measurement uses a **single set of offsets** including zero. At each origin compare each sampled bit with the bit at the origin. Record the histogram of these relative patterns across all twelve origins. Repeat in the reverse direction. Exchanging the two histograms is allowed. Shared origin labels between readings are discarded.

The 4,096 inputs have 122 representatives and 118 profiles. Exactly four pairs of representatives have the same profile. The disagreement counts, fixed five-position test and adaptive four-position test on those pairs are as follows.

| Representatives | Profile | Five-position counts | Chosen last offset | Four-position counts |
|---|---|---|---:|---|
| 83, 139 | 6, 6, 6, 6, 6, 4 | 1, 3 | 3 | 4, 2 |
| 107, 151 | 6, 6, 6, 8, 6, 6 | 0, 1 | 3 | 4, 2 |
| 179, 295 | 6, 8, 6, 6, 6, 6 | 1, 0 | 3 | 2, 0 |
| 283, 313 | 6, 8, 6, 4, 6, 10 | 2, 0 | 6 | 2, 0 |

For both tests, the count is the number of placements where all sampled signs agree, summed over twelve origins and two directions.

### One fixed test

Use offsets {0, 1, 2, 5, 6}. Report whether the count is one or two. In each row precisely one representative gives a yes.

Why do four positions fail? For every sorted choice $0\le a\le b\le c<12$, either 107 and 151 or 283 and 313 agree on the full two histograms for {0, a, b, c}, up to swapping directions. This rules out every function of that fixed observation and the profile. Sorting offsets permutes the bins consistently. Repetitions allow fewer positions.

### One test chosen from the profile

If $H_6=10$, use {0, 1, 2, 6}. Otherwise use {0, 1, 2, 3}. Report whether the count is exactly two. The choice itself is determined by the profile. Even recording **all** triples cannot do this, since 107 and 151 agree on all relative triple histograms, including when the two directions stay ordered.

### Connection to molecular geometry

In the ideal 72-carbon example each cell contains six carbons and twelve hydrogens. A cell sign is a model choice. The earlier molecular replay supplies actual coordinates and an exact distance histogram. Six distinguishable length bins in that construction recover the profile. A different solution counts edges between vertices of degrees 183 and 192 in a proximity graph with threshold 27.67463 Å, then keeps the second least significant bit. The [graph replay](https://github.com/graviterra/stereolib/blob/31c77b94d28dc0ba9cea38fab72fc8b611b32b1c/docs/research-notes/geometry/modes/README.md#one-extra-bit-is-both-necessary-and-sufficient) checks the arithmetic formula against the graph for all 4,096 words.

The [coordinate proof](coordinates.md) now derives the six counts and the full edge count directly from the supplied real geometry. It permits independent errors of at most 0.000100 Å per Cartesian component. The size bound concerns one fixed or profile-selected set of offsets. A statistic combining several different quartets is outside that comparison. The bit count does not measure experimental work. The model identifies mirror partners and supplies no claim of chemical stability.

## Proof register

Each name links to its declaration in this checkout. The last column links to its kernel assertion and its first Stereolib revision. The shared namespace is `TetraStereo.Combinatorics.Universal.Mode.Lift`.

| Name | Statement in brief | Audit |
|---|---|---|
| [normalize](../lean/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L98) | Every word maps to a listed representative with the same profile. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L123) · [original](https://github.com/graviterra/stereolib/blob/b44ecfff4652416b701263bb10c74576b399e7bb/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L98) |
| [census](../lean/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L102) | There are 122 distinct representatives with 118 profiles. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L124) · [original](https://github.com/graviterra/stereolib/blob/b44ecfff4652416b701263bb10c74576b399e7bb/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L102) |
| [tied](../lean/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L112) | Within the list, a tie means equality or a paired representative. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L125) · [original](https://github.com/graviterra/stereolib/blob/b44ecfff4652416b701263bb10c74576b399e7bb/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L112) |
| [all_ties](../lean/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L117) | The four pairs exhaust the ambiguity on all inputs. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L126) · [original](https://github.com/graviterra/stereolib/blob/b44ecfff4652416b701263bb10c74576b399e7bb/TetraStereo/Combinatorics/UniversalModeLiftClasses.lean#L117) |
| [sufficient](../lean/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L19) | An invariant bit that separates the pairs solves the problem. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L105) · [original](https://github.com/graviterra/stereolib/blob/c22b2547c5c8ee4fd5188ecbe8f54cd5896cb89a/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L19) |
| [profile_insufficient](../lean/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L36) | The profile alone has a collision. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L106) · [original](https://github.com/graviterra/stereolib/blob/c22b2547c5c8ee4fd5188ecbe8f54cd5896cb89a/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L36) |
| [edge_values](../lean/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L63) | The eight exceptional arithmetic counts are evaluated exactly. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L107) · [original](https://github.com/graviterra/stereolib/blob/c22b2547c5c8ee4fd5188ecbe8f54cd5896cb89a/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L63) |
| [edge_invariant](../lean/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L94) | The arithmetic count is unchanged on taking a representative. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L108) · [original](https://github.com/graviterra/stereolib/blob/c22b2547c5c8ee4fd5188ecbe8f54cd5896cb89a/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L94) |
| [edge_bit_resolves](../lean/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L98) | The second least significant bit of that count suffices. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L109) · [original](https://github.com/graviterra/stereolib/blob/c22b2547c5c8ee4fd5188ecbe8f54cd5896cb89a/TetraStereo/Combinatorics/UniversalModeLiftBit.lean#L98) |
| [four_fail](../lean/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L62) | Each fixed quartet misses at least one pair, even with all bins. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L126) · [original](https://github.com/graviterra/stereolib/blob/a4eac2675479fdd7bbc9e45a84592475dfad4a4c/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L62) |
| [five_values](../lean/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L83) | The five-position counts are evaluated on all four pairs. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L127) · [original](https://github.com/graviterra/stereolib/blob/a4eac2675479fdd7bbc9e45a84592475dfad4a4c/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L83) |
| [five_invariant](../lean/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L115) | The count is unchanged on taking a representative. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L128) · [original](https://github.com/graviterra/stereolib/blob/a4eac2675479fdd7bbc9e45a84592475dfad4a4c/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L115) |
| [five_resolves](../lean/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L119) | One bit of the five-position count resolves every class. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L129) · [original](https://github.com/graviterra/stereolib/blob/a4eac2675479fdd7bbc9e45a84592475dfad4a4c/TetraStereo/Combinatorics/UniversalModeLiftWindow.lean#L119) |
| [choice_uses_profile](../lean/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L25) | The choice uses the information already observed. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L95) · [original](https://github.com/graviterra/stereolib/blob/31c77b94d28dc0ba9cea38fab72fc8b611b32b1c/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L25) |
| [query_values](../lean/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L33) | The selected quartet gives the claimed eight counts. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L96) · [original](https://github.com/graviterra/stereolib/blob/31c77b94d28dc0ba9cea38fab72fc8b611b32b1c/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L33) |
| [all_triples_fail](../lean/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L47) | One pair agrees on all triples simultaneously. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L97) · [original](https://github.com/graviterra/stereolib/blob/31c77b94d28dc0ba9cea38fab72fc8b611b32b1c/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L47) |
| [query_invariant](../lean/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L84) | The selected count is unchanged on taking a representative. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L98) · [original](https://github.com/graviterra/stereolib/blob/31c77b94d28dc0ba9cea38fab72fc8b611b32b1c/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L84) |
| [adaptive_resolves](../lean/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L88) | The selected quartet supplies one sufficient bit. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L99) · [original](https://github.com/graviterra/stereolib/blob/31c77b94d28dc0ba9cea38fab72fc8b611b32b1c/TetraStereo/Combinatorics/UniversalModeLiftAdaptive.lean#L88) |

## Focused replay

Use Lean 4.28.0 and Python 3.11 or later. Start in the root of a Git checkout and inspect the plan first.

~~~sh
cd formalizations/lean
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalModeLiftAdaptive
~~~

The five selected modules are [KernelOnly](../lean/TetraStereo/KernelOnly.lean) and the four lift files. Follow the [aggregate memory requirements](../../verification/) before building. Confirm an enforced process-tree limit and sufficient host headroom. The focused Linux replay used a 4 GiB memory cap, zero swap and this command.

~~~sh
systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 -p RuntimeMaxSec=8min \
  python3 -B tools/build_lean_project_bounded.py \
  --module TetraStereo.Combinatorics.UniversalModeLiftAdaptive
~~~

The finite checks use kernel reduction in small blocks. The assertion command rejects proofs relying on compiler trust, placeholders or additional axioms. No native decision procedure is needed. This register is separate from the earlier selection of 146 declarations and the 223 checks in the eight-study supplement.

The [plan](focused-build.plan) and [fresh build log](focused-build.log) record a successful five-module run in this checkout with a fresh project cache. The aggregate memory peak was 2,632,552,448 bytes. These records cover this endpoint alone.
