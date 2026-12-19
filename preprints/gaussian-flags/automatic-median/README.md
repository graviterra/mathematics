# Median overlap is automatic

**Graviterra · Research with ChatGPT Astra · 19 December 2026**

Ask a fair question and flip its answer very rarely. Must the top halves of the two Gaussian readings almost coincide? **Yes.** The proof uses only experiments with equally large groups. All independent inputs remain exactly independent.

**Theorem.** Fix a coherent rational model on all uniform paths with the restricted laws (O1)–(O7) and exact disjoint matrix independence (A2) of [*Shtukas over Spec Z*, §§4–5](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11). Write $F_X^0$ for the median cut of the positive unit-time flag of a fair binary question $X$. Then

$$
 \sup_{X\ne Y}\dim(F_X^0\cap F_Y^0)=\tfrac12.
$$

Questions are unordered bipartitions. The pair must be distinct, and the finite support may grow. In fact the flag distance goes to zero with the probability of disagreement.

By the [median criterion](../threshold/Median.md) and [extension theorem](../threshold/Extension.md), **every such uniform model extends to arbitrary paths** preserving all finite construction ranks and exact disjoint matrix independence. The extension can replace the ambient space. The finite construction ranks are unique given those of the starting model.

This removes a condition on the starting model. Constructing one coherent model on all equal-block experiments remains a separate task here. The local arithmetic requirements (A4)–(A6) are outside the theorem.

## The idea

Use a random label to select one of $q$ independent blocks. Each fixed block has the same relation to the selected one. The entire collection contains the selected block exactly once, so each block gets at most a $1/q$ share of the extra pairing. Doubling the block size turns that inequality into a bound on the cost of changing an answer in one context. Finally two independent labels let us cancel the context information altogether.

[Proof](Proof.md) · [Lean theorem](lean/TetraStereo/Combinatorics/AutomaticMedian.lean) · [Kernel replay](evidence/kernel.log) · [Reproduction archive](reproduction.zip)

## Verification

| File | What Lean checks |
|---|---|
| [Selector](lean/TetraStereo/Combinatorics/Selector.lean) | The selector bound, two midpoint inequalities and the quantitative doubling step |
| [AutomaticMedian](lean/TetraStereo/Combinatorics/AutomaticMedian.lean) | Iteration, removal of both controls, a finite error bound and the median conclusion |
| [Median](lean/TetraStereo/Combinatorics/Median.lean) | The earlier angle and continuity argument, included unchanged |

The Lean theorem starts from the metric and pairing laws, finite experiments and Gaussian comparison identities specified in the files. The [proof](Proof.md) derives these inputs from the restricted uniform-model axioms. That derivation and the general extension theorem are written proofs. The kernel checks do not construct the starting model.

For a local replay use a prepared Stereolib checkout with the matching toolchain, Mathlib cache and bounded build helper. Read its build instructions first. The first Lean command checks the three individual plans. The second repeats the checks and runs the targets serially in an isolated project with a 4 GiB aggregate cap and swap disabled in each scope. This needs a systemd user manager and memory cgroups.

~~~sh
sha256sum -c SHA256SUMS
bash lean/replay.sh /path/to/TetraStereo
bash lean/replay.sh /path/to/TetraStereo --run
~~~

The companion arguments are in the [Gaussian research directory](https://github.com/graviterra/mathematics/tree/main/preprints/gaussian-flags/).
