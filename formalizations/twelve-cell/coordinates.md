# Reconstructing a twelve-cell ring from 216 points

[Research overview](../../README.md) · [Binary model and 18 results](README.md) · [26 coordinate results](#proof-register) · [Bounded replay](#replay) · [Stereolib source](https://github.com/graviterra/stereolib/blob/5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a/docs/research-notes/geometry/modes/README.md)

**A single bit about which distances meet at the same atom resolves all four ambiguities in the six counts.** In this C₇₂H₁₄₄ model, the atom list can arrive in any order. No cell assignment, bond list or element labels enter the readout.

For example, representatives 83 and 139 give exactly the same six counts (6, 6, 6, 6, 6, 4). In the two proximity graphs, 112 and 114 edges respectively join atoms of degrees 192 and 183. Halve the counts. The first result is even and the second is odd. The same bit separates the other three pairs.

| Ring representatives | Edges between the two degrees | Second lowest bit |
|---|---|---|
| 83 and 139 | 112 and 114 | 0 and 1 |
| 107 and 151 | 136 and 134 | 0 and 1 |
| 179 and 295 | 170 and 172 | 1 and 0 |
| 283 and 313 | 220 and 230 | 0 and 1 |

## Input and guarantee

A word $w$ of twelve bits lifts each cell in one of two directions. The [input cell](../lean/TetraStereo/Combinatorics/UniversalModeLiftCoordinates.lean) contains six carbon sites and twelve hydrogen sites. Successive cells rotate by 30°. The target is the least word under rotation, reversal and flipping all signs. There are 4,096 inputs, 122 representatives and 118 different profiles.

Suppose some ordering of the points fits this model with independent errors of at most **0.000100 Å per Cartesian coordinate** in the model frame. The theorem [`atom_readout`](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L182) proves that applying the decoder to their squared distances returns exactly `[canonical w]`. The more general [`unlabelled_readout`](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L174) accepts any squared-distance matrix agreeing with a fitting frame under some bijection. This covers rigid repositioning because only those distances enter the hypothesis.

The distinction between **arbitrary labels** and **lost incidence** matters. Permuting a matrix's rows and columns together preserves which distances share an endpoint. Sorting its entries into a list loses that information. The six counts can use the list. The graph calculation needs the common endpoints. The unknown bijection appears only in the fit hypothesis. The decoder never searches for it.

## The measurement

1. Compute squared distances, using one millionth of an ångström as the coordinate unit in Lean. Count ordered pairs within 0.060 Å² of each [squared-distance center](https://github.com/graviterra/stereolib/blob/5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a/docs/research-notes/geometry/modes/README.md#recovering-a-ring-profile-from-perturbed-atomic-coordinates), including the endpoints. Halve the first five counts. The sixth already counts each antipodal pair twice.
2. Join distinct points **strictly closer than 27.67463 Å**. This defines a proximity graph, independent of chemical bonds. The diagonal passes the threshold, so subtract one from each row sum to obtain its degree.
3. Count edges $E$ from degree 192 to degree 183. Each qualifying undirected edge contributes once because its endpoints have different degrees. Retain $\lfloor E/2\rfloor \bmod 2$.
4. Filter the 122 representatives using the six counts and that bit. The answer is a singleton for every permitted input.

## Why the arithmetic formula works

Let $H$ and $L$ be the sites of degrees 192 and 183. There are $|H||L|$ candidate pairs. The distance bounds rule out all missing edges except those at directed cell offsets 5, 6 and 7. The theorem `graph_balance` counts each exclusion in the corresponding offset term, giving

$$
E + M_5 + M_6 + M_7 = |H||L|.
$$

Each term can be written as a sum of indicators over twelve origins. Rotation of a twelve-bit mask shifts the origin, intersection imposes both conditions, and its bit count sums the indicators. The theorem `graph_count_eq` proves these expressions equal the **entire** measured count before any bit is discarded. In particular, no integer subtraction in the formula can hide an overcount of missing edges. Combining this identity with [`edge_bit_resolves`](README.md#proof-register) yields reconstruction for two independently perturbed frames. Reindexing the finite sums removes the need to give the decoder a cell assignment.

The model and tolerance are hypotheses. A singleton outside this family is no certificate of membership. The theorem does not determine absolute handedness, establish chemical stability or validate floating-point arithmetic. The one-bit bound measures information retained **after** the six counts. Computing that bit uses many comparisons. The [four-versus-five position theorem](README.md) concerns a separate measurement protocol.

## Proof register

All 26 declarations below are in `TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial`. Each has an explicit kernel-authority check. The [18 earlier checks](README.md#proof-register) bring this focused chain to 44. The historical 146-declaration selection and 223-check geometry supplement have separate scopes.

| Declaration | Result | Authority |
|---|---|---|
| [`fits_sound`](../lean/TetraStereo/Combinatorics/UniversalModeLiftRadicals.lean#L95) | An accepted radical enclosure puts a real coordinate within one tick of its integer value. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftRadicals.lean#L116) |
| [`interpret`](../lean/TetraStereo/Combinatorics/UniversalModeLiftCoordinates.lean#L82) | The scaled arithmetic for the rotated sites represents the real coordinates. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftCoordinates.lean#L356) |
| [`certified`](../lean/TetraStereo/Combinatorics/UniversalModeLiftCoordinates.lean#L345) | All 216 model positions have the stated tick enclosures and size bounds. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftCoordinates.lean#L357) |
| [`exact_frame`](../lean/TetraStereo/Combinatorics/UniversalModeLiftDistances.lean#L20) | The ideal positions themselves satisfy the fit condition. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftDistances.lean#L156) |
| [`reduce`](../lean/TetraStereo/Combinatorics/UniversalModeLiftDistances.lean#L68) | Ideal pair distances reduce to an offset, two roles and a relative sign. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftDistances.lean#L157) |
| [`distance_error`](../lean/TetraStereo/Combinatorics/UniversalModeLiftDistances.lean#L132) | Squared distances stay within 0.040 Å² of their integer templates. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftDistances.lean#L158) |
| [`edge_spec`](../lean/TetraStereo/Combinatorics/UniversalModeLiftTemplates.lean#L75) | Every threshold comparison agrees with its template. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftTemplates.lean#L115) |
| [`hit_spec`](../lean/TetraStereo/Combinatorics/UniversalModeLiftTemplates.lean#L90) | Each of the six windows selects exactly the intended pairs. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftTemplates.lean#L116) |
| [`turn_bit`](../lean/TetraStereo/Combinatorics/UniversalModeLiftMasks.lean#L64) | Reading a bit after rotation implements cyclic indexing. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftMasks.lean#L133) |
| [`pop_sum`](../lean/TetraStereo/Combinatorics/UniversalModeLiftMasks.lean#L106) | The bit weight equals the sum of the twelve indicators. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftMasks.lean#L134) |
| [`lag_sum`](../lean/TetraStereo/Combinatorics/UniversalModeLiftMasks.lean#L116) | A lag is a sum of relative signs over all origins. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftMasks.lean#L135) |
| [`lag_reverse`](../lean/TetraStereo/Combinatorics/UniversalModeLiftMasks.lean#L125) | Opposite directions give the same lag. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftMasks.lean#L136) |
| [`recover`](../lean/TetraStereo/Combinatorics/UniversalModeLiftProfile.lean#L48) | A normalized window count recovers its lag. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftProfile.lean#L98) |
| [`profile_from_atoms`](../lean/TetraStereo/Combinatorics/UniversalModeLiftProfile.lean#L88) | The six measurements recover the whole profile. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftProfile.lean#L99) |
| [`degree_eq`](../lean/TetraStereo/Combinatorics/UniversalModeLiftDegrees.lean#L92) | The measured degree at a role equals its prescribed local count. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftDegrees.lean#L139) |
| [`high_eq`](../lean/TetraStereo/Combinatorics/UniversalModeLiftDegrees.lean#L125) | Identify all sites of degree 192. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftDegrees.lean#L140) |
| [`low_eq`](../lean/TetraStereo/Combinatorics/UniversalModeLiftDegrees.lean#L132) | Identify all sites of degree 183. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftDegrees.lean#L141) |
| [`graph_balance`](../lean/TetraStereo/Combinatorics/UniversalModeLiftGraph.lean#L88) | Edges plus the excluded pairs exhaust the product of the two degree classes. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftGraph.lean#L98) |
| [`graph_count_eq`](../lean/TetraStereo/Combinatorics/UniversalModeLiftDecoder.lean#L48) | The graph on a fitting frame gives exactly the arithmetic edge count. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftDecoder.lean#L110) |
| [`bit_from_atoms`](../lean/TetraStereo/Combinatorics/UniversalModeLiftDecoder.lean#L97) | The second lowest bit of that count equals the resolving bit. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftDecoder.lean#L111) |
| [`reconstruction`](../lean/TetraStereo/Combinatorics/UniversalModeLiftDecoder.lean#L103) | Agreement on the seven outputs is equivalent to equality of canonical words. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftDecoder.lean#L112) |
| [`unlabelled_count`](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L126) | Arbitrary indexing of the matrix gives the same edge count. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L197) |
| [`unlabelled_profile`](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L131) | Arbitrary indexing gives the same six lags. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L198) |
| [`unique_candidate`](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L154) | Filtering the representative list by a valid signature gives a singleton. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L199) |
| [`unlabelled_readout`](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L174) | The matrix alone gives the singleton containing the correct representative. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L200) |
| [`atom_readout`](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L182) | Compute the same singleton directly from arbitrarily ordered coordinates. | [check](../lean/TetraStereo/Combinatorics/UniversalModeLiftReadout.lean#L201) |

## Replay

Use Lean 4.28.0, Python 3.11 or later and the [bounded build instructions](../../verification/). Inspect the plan before starting the build. From the repository root run

~~~sh
cd formalizations/lean
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalModeLiftReadout
~~~

The [plan](coordinates-build.plan) selects 15 project modules including the kernel assertion command. The [build record](coordinates-build.log) uses a fresh project cache and the pinned upstream dependency caches. The aggregate limit applies to the entire build process tree. On a Linux host with the required cgroup controls and sufficient headroom, the focused replay is

~~~sh
systemd-run --user --scope -p MemoryMax=5G -p MemorySwapMax=0 -p RuntimeMaxSec=8min \
  bash -ec '
    dir=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
    test "$(cat "$dir/memory.max")" = 5368709120
    test "$(cat "$dir/memory.swap.max")" = 0
    python3 -B tools/build_lean_project_bounded.py \
      --module TetraStereo.Combinatorics.UniversalModeLiftReadout
  '
~~~

The [independent finite calculation](https://github.com/graviterra/stereolib/blob/5170d33f0048bde4eb7ae638bf2070e3eb0d2e5a/docs/research-notes/geometry/modes/README.md#one-extra-bit-is-both-necessary-and-sufficient) checks the ideal distance templates and all 4,096 graph counts. The Lean proof starts from the stated real coordinate model and requires no output from that calculation.
