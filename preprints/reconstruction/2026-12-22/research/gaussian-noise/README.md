# Replication, noise and a physical test

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

[Tensor theorem and proof](RIGIDITY.md) · [Arbitrarily deep tail events](TAIL.md) · [Two-qubit protocol](EXPERIMENT.md) · [Lean source](TetraStereo/Gaussian) · [Axiom audit](evidence/axioms.txt)

This independent export accompanies the research notes *What survives* and *One more observer*. Its main new question is whether an independent physical duplication of three cuts preserves their rank relations. The calculations give a precise reason the standard tensor realization can fail. They also give a testable inequality once an explicit rule identifies cuts with measurement directions.

**Verification scope.** All 28 included Lean modules were elaborated and replayed with Lean 4.28.0's leanchecker. The 193 distinct printed axiom audits report only propext, Classical.choice and Quot.sound. The count describes audited declarations, including lemmas. The modules contain conditional theorems. A clean logical audit leaves the hypotheses of each theorem intact. The complete derivation of every input from the published axioms remains unfinished.

## Main entry points

| Source | Checked result | Inputs that matter |
|---|---|---|
| [TailEvent](TetraStereo/Gaussian/TailEvent.lean) | In the explicit signed model a single half-line has negative weight under a single exponential-moment condition. With all required moments and unbounded upper support such witnesses occur beyond every cutoff. | The independent product model and moment and support assumptions. The translation from the trine table is given in the [proof note](TAIL.md). |
| [TensorWindow](TetraStereo/Gaussian/TensorWindow.lean) and [TensorCost](TetraStereo/Gaussian/TensorCost.lean) | Independent draws force the same containment almost everywhere on a product window. The raw rank gain is at least the product of the two failure probabilities. | The rectangular subspace inclusions, independent draws and integrable ranks. The rank equality used in the zero-gain corollary is the specialization required of the proposed realization. |
| [Strata](TetraStereo/Gaussian/Strata.lean) | Top-grade eligibility, median condition, a guarded product window, and the $3/4$ to $19/24$ rank change. | Exchangeability, sign balance, baseline and the indicated local rank contributions. The [written derivation](EXPERIMENT.md) supplies the Gaussian reasoning. |
| [Witness](TetraStereo/Gaussian/Witness.lean) | A weighted score inequality for dependent complex detector vectors and the $9/10$ selective probe calculation for a tensor trine Gram matrix. | Norm bounds or the specified Gram entries. This optional probe differs from the primary test. |
| [Born](TetraStereo/Gaussian/Born.lean), [Game](TetraStereo/Gaussian/Game.lean), [Lab](TetraStereo/Gaussian/Lab.lean), [Shots](TetraStereo/Gaussian/Shots.lean) | Plane ceiling $5/6$, product prediction $23/24$, and the 400-shot test. | Equal expected ranks, an eligible distribution absolutely continuous with respect to the rank distribution, a two-vector orthonormal frame covering the first two cuts, unit detector vectors in the respective cuts, preparation maps of appropriate trace and conditional calibration. |
| [Loss](TetraStereo/Gaussian/Loss.lean), [LossLab](TetraStereo/Gaussian/LossLab.lean), [LossShots](TetraStereo/Gaussian/LossShots.lean) | Sharp ceiling $8/9$ under unequal efficiencies, the 1,500-shot false-rejection guarantee, and conditional power at least $39/40$ at ideal or better win rates. | Efficiency shared within a detector column. The aggregate ideal score must have the displayed realization. The $1/60$ per-history error budget is a design assumption. The proofs cannot verify an apparatus or its source of randomness. |

## Scope by section of *What survives*

| Sections | What is proved in Lean | Outstanding identifications or inputs |
|---|---|---|
| 1–5 | [Sign](TetraStereo/Gaussian/Sign.lean), [SignRows](TetraStereo/Gaussian/SignRows.lean), [SignPositive](TetraStereo/Gaussian/SignPositive.lean), [SignTilt](TetraStereo/Gaussian/SignTilt.lean) prove weighted integrability, strict positivity for at most two misses, the tilted covariance gap from mixture bounds, the alternating sign argument and negativity of the raw integral with three misses. | The compatible prefix law, strict mean gap, conditional mixture comparison, rank and tail data, and the displayed integrability hypotheses are explicit. The field construction of these inputs, the distributional derivative formula (2), its identification with (3), and the full compatibility equivalence remain outside the package. |
| 6 | [Cone](TetraStereo/Gaussian/Cone.lean) and [ConeMeasure](TetraStereo/Gaussian/ConeMeasure.lean) prove modular loss, the all-miss bound, the cone and box comparison, and negativity for $t\ge9\sqrt2/2$. | Conditional Gaussian cut identities, density bound, the tilted-measure reduction and the two weighted volumes are inputs. |
| 7 | [Moment](TetraStereo/Gaussian/Moment.lean) proves persistence under correlated noise from one finite exponential moment and dominated translated cutoffs. [Square](TetraStereo/Gaussian/Square.lean) proves existence of a finite polynomial with negative square moment, by explicit Taylor truncation. | The cutoff estimates and convergence, and the absolutely convergent directional moment series at one, are inputs. The square theorem gives no universal degree bound. |
| 8–9.1 | [Heat](TetraStereo/Gaussian/Heat.lean), [HeatRate](TetraStereo/Gaussian/HeatRate.lean), [HeatKernel](TetraStereo/Gaussian/HeatKernel.lean) construct a probability measure from the bounded expansion, prove a sufficient Laplace bound, the positive-part comparison, the moving-box estimate, both logarithmic rates and the first-negative distance limit. | The derivative expansion and bounds, mass and event identification must be supplied. For the asymptotic theorem the completed-square density requires continuity, growth, mass, a nearest zero and uniform leading behavior with a nonzero centered coefficient. |
| 10–11 | [Sequential](TetraStereo/Gaussian/Sequential.lean), [SequentialTrine](TetraStereo/Gaussian/SequentialTrine.lean), [SequentialTest](TetraStereo/Gaussian/SequentialTest.lean) prove the trace comparison, sharp pooled bound, explicit trine computations, table obstructions, and signed moments $3,-9$. | Binned moment convergence, tracial hypotheses and the specified Gaussian moment values. A signed fourth moment is a consequence of the formal table, never a negative observed fourth power. |
| 12–12.2 | [Sharp](TetraStereo/Gaussian/Sharp.lean) proves existence and uniqueness of the critical positive root, its nearest-zero property, single-crossing comparison, diagonal necessity and a probability-law threshold for the explicit smoothed signed density. | The kernel assumptions include positivity, boundedness, continuity, normalization, growth and a translation limit at finite slope. The Laplace sign specialization is separate. Identifying the density with the original ranks, deriving every slope condition from log concavity, the Gaussian ray formula and its numerical roots remain outside. |
| 13–14 | [Pattern](TetraStereo/Gaussian/Pattern.lean) proves the rational sign construction, marginal detection of downward-closed families, uniform sampling, the entropy step, parity identities, variance formula and recovery of weights. | The entropy result uses pairing bounds. The variance theorem uses a local covariance rule on the tree. The field-level derivation of that rule and Gaussianity remain additional work. |
| 15 | [Moment.replica_rigidity](TetraStereo/Gaussian/Moment.lean) proves that countably many separating tests with vanishing replica defects force a constant latent parameter almost surely. | The replica mixture, passage of arithmetic independence through cut limits and separation of covariance matrices by the given tests require their own proofs. |

These results do not construct an absolute shtuka or settle [Question 4](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=55). They place restrictions on candidate tensor realizations.

## Reproduction

Use the included replay script from the export directory with the absolute path of a prepared TetraStereo checkout as its first argument. It compares the pin files, symlinks the checkout's cached packages, checks for cached imports and copies only the requested local sources into an isolated directory under the checkout's tmp directory. It performs the bounded helper's plan check before it starts the build. The build and checker run inside a user systemd scope with 5 GiB aggregate memory and zero swap. The helper and the pinned dependency cache are external prerequisites. Read the checkout's build instructions first.

~~~bash
sha256sum --check evidence/sources.sha256
for batch in analysis projectors losses extension tail
do
  ./replay.sh "$CHECKOUT" --run $(cat "$batch.txt") || exit 1
done
python3 -B predictions.py
~~~

There are five separate dependency-closed replays. Overlapping modules have the same source hashes. Each driver's log includes the plan, the bounded build output, the checker output, the peak memory reading and the final source verification.

- [Analysis](evidence/analysis/driver.log) covers the sign, noise, mixture and pattern theorems.
- [Projectors](evidence/projectors/driver.log) covers the quantum and ideal experimental theorems.
- [Losses](evidence/losses/driver.log) covers the efficiency extension.
- [Extension](evidence/extension/driver.log) covers polynomial squares and quantitative tensor rigidity.
- [Tail events](evidence/tail/driver.log) covers the direct half-line obstruction.

[All modules](modules.txt) · [Source digests](evidence/sources.sha256) · [Exact IID design forecasts](evidence/predictions.txt)

The Lean files are an independent generated export and make no changes to the TetraStereo library, its catalogs or its preserved evidence. No laboratory data were collected.

