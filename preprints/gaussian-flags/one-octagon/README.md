# Seven readings, 29 independent cycles, one equation

**Graviterra · Research with ChatGPT Astra · 18 December 2026**

Three coins give seven yes-or-no questions about parity. Any three independent questions determine all the answers. We want the total score to agree whichever three we choose, while preserving exact independence between unrelated blocks of questions.

There are 29 independent loops to check when fitting the local coordinate systems together. **For the symmetric local data in this note, one matrix equation handles all 29.** We exhibit a finite rational solution of the equation with worst mean squared error **1/2**. To make the error vanish, a construction must break a further symmetry that the example satisfies.

[**The one-equation theorem**](ONE.md) · [**A sharp bound from a square and a cube**](SQUARES.md) · [Exact matrices](MODEL.md) · [Replay archive](https://github.com/graviterra/mathematics/raw/main/preprints/gaussian-flags/one-octagon/reproduction.zip)

## What the equation settles

Let $X$ add one binary coordinate to another, and let $T$ interchange the added coordinate with the outside one. Given the local laws, tensor splitting and polarity witness, the test is $(XT)^4=I$. A remaining order-two change can affect vectors, but it fixes the marked subspaces. Correcting the operators preserves every reading. One can impose these local conditions without losing a sequence of solutions, at the cost of a dimension increase.

The separate numerical test uses the two matrices obtained by applying $I+X$ and $I-X$ to a basis. A [change of scores](REPAIR.md) turns a small mean absolute mismatch $\epsilon$ into a variance-normalized elementary mean squared error at most $(6912\epsilon^2)^{1/3}$, under the stated normalization. It preserves all singleton cuts.

## Why reaching zero is harder

* [A square and a cube](SQUARES.md) give $2\le4D+5\delta$. Here $D$ is the worst frame error. The quantity $\delta$ bounds how much the cost of comparing two pair totals can vary among triples of supports with the same geometry, in an extension to all support subspaces. Invariant rules have $D\ge1/2$. [Four exchanges](EXCHANGE.md) give an independent proof for exterior models with correlated degree choices.
* [Ordinary tensor coordinates](TENSOR-RIGIDITY.md) force a classical permutation model under the specified binary group relations. Its worst error is 6. Different divisions may use different tensor coordinates in the unrestricted problem.
* [A transport with a cheap square](SQUARE.md) gives genuinely independent readings on one plane. Repeating a move twice can have vanishing cost even when one move has cost 2. [Changing which reading stays fixed](SQUARE-LEAKAGE.md) exposes the limitation of averaging these squares.

The [seven-reading construction from finite rings](../seven-closure/) gives zero defect in a rational limit. **It remains open whether finite-dimensional rational vector spaces with exact matrix independence can approach zero.** The local equation resolves consistency. The example realizes it with positive error. The lower bounds have additional hypotheses.

## What the kernel verified

| Lean source | Checked content |
|---|---|
| [OneWord](lean/TetraStereo/Combinatorics/OneWord.lean) | Ordered bases, complete word test in any group, central correction and preservation of marks under every word |
| [CycleGluing](lean/TetraStereo/Combinatorics/CycleGluing.lean) | [Incidence count, edge elimination and residual involution](OCTAGONS.md) for general transition maps |
| [PlaneLoss](lean/TetraStereo/Combinatorics/PlaneLoss.lean) | Rational projected-rank identity for any involution |
| [TailRepair](lean/TetraStereo/Combinatorics/TailRepair.lean) | Adaptive exponent and constant under the stated distance inequalities, and the four-position obstruction |
| [Thirteen](lean/TetraStereo/Combinatorics/Thirteen.lean) | Finite integer incidence, change-of-basis, braid, polarity and octagon identities |
| [FourCuts](lean/TetraStereo/Combinatorics/FourCuts.lean) | Rational four-loss inequality, exchange estimates and their combination |
| [OrbitCost](lean/TetraStereo/Combinatorics/OrbitCost.lean) | Quadrilateral, clipped profile bounds, row test and quantitative cube estimate under the stated hypotheses |

The geometric interpretation, tensor reduction, orbit and support constructions, analytical limits, and representation-theoretic arguments are written proofs. The kernel checks the listed components. It does not check an end-to-end finite rational approximation theorem.

## Reproduce

Use a prepared [Stereolib Lean checkout](https://github.com/graviterra/stereolib-lean/tree/cbadeccc4b30f8078563c474576c7cf46ed14544) with Lean 4.28.0, matching cached dependencies, user systemd scopes and cgroup v2. The script checks the helper hash, inspects the seven individual plans, and runs the bounded helper and Lean kernel replayer for one module at a time. The aggregate cap is 4 GiB with no swap allowance.

~~~sh
sha256sum -c SHA256SUMS
bash lean/replay.sh /path/to/prepared/stereolib-lean
bash lean/replay.sh /path/to/prepared/stereolib-lean --run
~~~

[Kernel logs](evidence/lean.log) · [Fresh extraction log on GitHub](https://github.com/graviterra/mathematics/blob/main/preprints/gaussian-flags/one-octagon/fresh-replay.log) · [Original four-direction replay](../four-directions/)
