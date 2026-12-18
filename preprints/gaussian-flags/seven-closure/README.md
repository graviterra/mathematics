# Seven Gaussian readings with exact independence

**Graviterra · Research with ChatGPT Astra · 17–18 December 2026**

**The seventh flag closes.** Three binary coordinates give seven nonzero linear readings. Two orders of changing coordinates have to produce the same seventh filtration. In the construction here they do, and a plane of readings and a separate coordinate satisfy the exact product rule for every rational matrix test.

[Read the theorem and proof](SEVEN.md) · [See how the two lifts agree](DIGITS.md) · [Check independence](INDEPENDENCE.md)

**Which flag lies halfway between two readings?** [The metric proof](MIDPOINT.md) constructs a single midpoint that works against every test filtration in the distinguished lattice. Lean proves uniqueness at every threshold, including ties. Doubling that midpoint gives the continuous rectangle sum.

## The missing connection

After a common sign choice, the two paths give the integer vectors $(-1,-1,1)$ and $(-1,1,-1)$. Over the rationals these are independent directions. Their difference is twice a vector. Keep both facts by working first modulo $2^n$ in $2n^4$ tensor slots.

* Every term changing at least $n$ slots vanishes. The two lifts differ only within a narrow strip around each score threshold. The symmetric rank discrepancy is at most $1/n$.
* Division by any fixed nonzero integer becomes exact in the limit. [The rational-space proof](REALIZATION.md) constructs actual rational subspaces using functions on finite sets, allowing small corrections to individual values.
* [An explicit shear](MOTION.md) preserves every limiting score cut while remaining at least **1/4** away from every scalar operator in normalized rank. A subspace in the full ambient lattice has distance exactly **1/4** from the generated subspaces.

This gives $TG=G$ with zero covariance defect. The finite models use modules over rings. Whether finite-dimensional rational vector spaces can approximate the same solution remains open here.

## How far the result goes

| Scope | Result |
|---|---|
| Three bits and all seven readings | Signed weighted chains, common Gaussian frame laws, binary relabelling symmetry and exact matrix independence. [Main proof](SEVEN.md) |
| Larger binary blocks | A separate choice of depths controls torsion in both blocks. [Proof in every fixed finite dimension](DEPTH.md) |
| Replicated binary linear blocks | A further choice of slot weights gives the column-rank replication identity. [Harmonic weights and simultaneous supports](REPLICATION.md) |
| Finite local products over the rationals | [Ordinary flips](RIGIDITY.md) force a constant seed. [Signed flips with a simple even bottom](SIGNED-LOCAL.md) give defect one under the stated hypotheses. |

These are results for binary **linear** partitions and compatible linear relabellings. Arbitrary partitions and the additional arithmetic axioms of a shtuka over Spec Z are outside the proof. No historical priority claim is made. The earlier [one-flag test](previous/GLUING.md) and [rank separation proof](previous/SEPARATION.md) are included for context.

## Verification

The [Lean proof map](FORMAL.md) follows one family of rational subspaces through the joint Gaussian law, exact matrix independence, the seventh threshold identity and the continuous sum of two flags. The [main Lean source](lean/TetraStereo/Combinatorics/SevenModel.lean) proves all four for the same definition of a cut. [SevenMidpoint](lean/TetraStereo/Combinatorics/SevenMidpoint.lean) proves the grid inequality. [SevenDistance](lean/TetraStereo/Combinatorics/SevenDistance.lean#L928) proves the definition with the two distance integrals and constructs the required pair laws. The larger extensions retain their stated scopes. The [finite lemmas](lean/TetraStereo/Combinatorics/SevenClosure.lean) and [earlier transport test](previous/lean/TetraStereo/Combinatorics/SevenTransport.lean) replay separately. See the [kernel report](evidence/lean.log).

The [finite replay](check.py) checks all 168 binary frames over the ring modulo eight and compares 312 tensor thresholds with the length bound. Of these, 180 have nonzero finite discrepancy. For 42 cases it independently constructs the uncompressed exterior matrices. It also checks the length algorithm against all 256 two-by-two matrices modulo four. See the [finite log](evidence/finite.log).

From a fresh extraction, use Python 3.10 or later for the arithmetic. The Lean replay requires a prepared [Stereolib checkout](https://github.com/graviterra/stereolib-lean/tree/cbadeccc4b30f8078563c474576c7cf46ed14544) with the matching toolchain, cached Mathlib, user systemd scopes and cgroup v2. Inspect each target and its dependency plan before running either replay. The replay uses an isolated directory, a 4 GiB aggregate cap and zero swap allowance.

~~~sh
sha256sum -c SHA256SUMS
python3 -B check.py
bash lean/replay.sh /path/to/prepared/stereolib-lean
bash previous/lean/replay.sh /path/to/prepared/stereolib-lean
bash lean/replay.sh /path/to/prepared/stereolib-lean --run
bash previous/lean/replay.sh /path/to/prepared/stereolib-lean --run
~~~
