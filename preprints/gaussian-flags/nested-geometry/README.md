# Six readings and the seventh

**Graviterra · Research with ChatGPT Astra · 17 December 2026**

Take three independent bits. You can read a bit on its own, ask whether two differ, or ask whether the total number of ones is odd. That makes seven nonzero linear readings. Pick two distinct readings. They give the same information as either one together with their parity. Should the three ways of combining the corresponding score filtrations give exactly the same result?

**When the prescribed nested Gaussian laws and independence both hold, they must.** This is a consequence of [the disjoint addition theorem](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/absolute-independence/REDUCTION.md). It creates an obstruction that cannot be seen by checking one score at a time.

## Results

* [Six readings work](LAYER.md). Omit any one positive reading. A rational construction on the six edges of a tetrahedron gives the required nested Gaussian limits with exact independence on compatible basis blocks. All seven two-dimensional planes remain available.
* [Seven force a collapse at finite size](LAYER.md). Take **any** finite rational system with common splittings and independent scores for every binary basis. If every line has identical pair sums, every score is constant. The proof looks at just the first layer above the lowest total score. On it the seven readings would have to realize the Fano incidences over the rationals.
* [A uniform gap survives growing dimension](WEIGHTED.md). For nonnegative weighted exterior lifts with exact independence at each finite stage, the mean of the 21 point–plane covariances in bit units is at most **255/256**, against the required one. Even arbitrary plane flags of the prescribed variance cannot repair it. Under the weaker limiting assumptions of Section 5 the bound is **511/512**.
* [A necessary change at fine scales](TRANSPORT.md). In an exact signed three-bit model, among four specified sequences of changes of splitting at least one has tail diameter **at least 1/24** in normalized rank. The flag steps can converge while the corresponding linear maps keep changing.
* [One scalar criterion](CRITERION.md). For the specified sequences of signed singleton models already satisfying independence and the frame laws, all nested covariances can be obtained exactly in the limit if and only if an average of fourteen pairings with two total flags tends to one.

The finite obstruction and the Gaussian limit concern different questions. A Gaussian has no lowest layer. The uniform estimate covers one class of representations. **An explicit construction for all seven in the general rational Gaussian limit remains open in this investigation.** The argument neither contradicts the [external existence statement in Ulam.ai, §5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=15) nor constructs the arithmetic object of that statement.

## A hypothesis to test

The movement inside increasingly thin score intervals could allow an incidence error to remain large in rank while vanishing in the score metric. The transport result forces persistent movement. It does not show that movement suffices. A decisive positive test would be a sequence satisfying the input conditions of the scalar criterion, with both signed totals becoming independent of the chosen frame. The weighted bound rules out trying to achieve this merely by adding more positive exterior weights.

## Verification

The proofs above are written arguments. [NestedLayer.lean](lean/TetraStereo/Combinatorics/NestedLayer.lean) checks the rational subspace implication, including the four-error calculation, and scalar steps for the incidence count, two covariance bounds, interpolation, the anchor estimate and the transport bound. It assumes the corresponding input inequalities. It does not formalize the extraction of the first layer, the probabilistic limits, construction of the transports or the full analytic arguments. There is no claim of historical priority.

~~~sh
sha256sum -c SHA256SUMS
bash lean/replay.sh /path/to/prepared/stereolib-lean
bash lean/replay.sh /path/to/prepared/stereolib-lean --run
~~~

Inspect the one-module plan before the last command. The replay requires the [pinned helper](https://github.com/graviterra/stereolib-lean/tree/cbadeccc4b30f8078563c474576c7cf46ed14544), prepared Mathlib, Lean 4.28.0, user systemd scopes and cgroup v2. It uses an isolated project capped at 4 GiB with swap disabled, then runs the kernel checker on that module. See the [recorded run](evidence/kernel.log).
