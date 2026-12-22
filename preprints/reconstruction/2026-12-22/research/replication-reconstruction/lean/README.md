# Kernel replay for the convex geometry results

**Graviterra** · Independent composition

[Research guide](../CONVEXITY.md) · [Classification](../THEOREM.md) · [Product](../PRODUCT.md) · [Transpose duality](../DUALITY.md)

These seventeen Lean modules form an isolated export for Lean 4.28.0 and Mathlib 4.28.0. The seven replays used fresh local module directories and the prepared checkout's pinned package cache. None of the modules needs an import from the Gaussian or stereochemistry development.

## What the formal statements cover

**Classification and reconstruction.** [Basis](TetraStereo/Replication/Basis.lean) proves the equivalence of anti-exchange and least generating sets on finite ground sets. [Amplify](TetraStereo/Replication/Amplify.lean) proves anti-exchange from composition. [Ranking](TetraStereo/Replication/Ranking.lean) and [Realize](TetraStereo/Replication/Realize.lean) construct a realizing system of natural-number scores. [Recover](TetraStereo/Replication/Recover.lean) gives the public conclusions in namespace `Replication`.

* `classification` and `classification_bases` give both directions for a finite closure operator. The precise conditions are empty set closed and anti-exchange, equivalently empty set closed and existence of a least basis for every closed set.
* `winner_iff_extreme` and `reconstruction` say a label is indispensable exactly when it wins strictly on some test, and two families give equal observations exactly when their strict winners coincide.
* An experiment has a nonempty set of tests, nonnegative real scores, closure under pointwise multiplication and distinct profiles. One may read a positive score as an exponential of an additive score and zero as impossibility. The construction uses base two. Observations record all attained lower bounds on the maximum. The empty family attains no bound, so this convention distinguishes it even from a family with only zero scores.

**The cover operation.** [Cover](TetraStereo/Replication/Cover.lean) defines a closure operator for a collection of slots and proves the escape criterion, flattening and inheritance of anti-exchange from any one slot. [Fast](TetraStereo/Replication/Fast.lean) proves the lower bound on the hidden set for a finite sum of real scores, simultaneous attainment by zero-one scores when the individual closures fix the empty set, and saturation at singleton closure with one slot per label. See `cover_flatten`, `cover_antiExchange`, `cover_bound`, `bit_attains` and `cover_saturation`. The ground set is finite. The coloring interpretation and the infinite topological limit are written arguments.

**Finite budgets.** [Contact](TetraStereo/Replication/Contact.lean) constructs tight witnesses for a minimal infeasible family on a finite set. [Parity](TetraStereo/Replication/Parity.lean) assigns each rival a distinct nonempty subset of the primitive probes using the odd counts of a shortest tight witness. In namespace `Replication.FiniteBudget`, `premise_bound` uses additive totals, a blocker on every nonempty word through budget $N$, and a strict win after each single deletion. For $m$ rivals and $d$ probes it proves both
$$
 m\le\sum_{j=1}^{\min(d,N)}\binom dj,\qquad m\le 2^d-1.
$$
The general lower bounds and asymptotic comparisons are written arguments. A four-dimensional construction is checked below.

**First wins.** [Wins](TetraStereo/Replication/Wins.lean) bounds the sum of the number of rivals and the number of different parities of winning count vectors at the next budget. [WinRank](TetraStereo/Replication/WinRank.lean) proves that one minimum-squared-norm winner per parity spans all the winners. With $W$ the set of first wins, `first_rank` yields
$$
 m+\operatorname{rank}_{\mathbb R}(W)\le2^d-1.
$$
For nonempty $W$ the rank equals its affine dimension plus one because every count vector has the same nonzero sum. That identification is written mathematics. [Missing](TetraStereo/Replication/Missing.lean) proves `strict_parity`, giving $m+1\le 2^d-1$ whenever there are at least two indispensable rivals. It uses a shortest win of the relaxed inequality system and does not require an actual win in the original system. See [the theorem and sharpness results](../NEAR-PARITY.md).

**Parity descent and a lower bound.** [Descent](TetraStereo/Replication/Descent.lean) proves that a doubling trace exists for integral strict solutions under finite hypotheses on parity representatives, exact lattice cuts, and gain signs. It gives minimum cost and uniqueness under the stated cost conditions and proves the sign and tie inequalities used for integer strictification. [Fourteen](TetraStereo/Replication/Fourteen.lean) checks those hypotheses for a concrete four-dimensional configuration. Its theorem `Replication.Fourteen.fourteen` supplies private strict comparisons, absence of ties through the exit and a unique first win at every $T=30+11a+7b+3c$ for natural $a,b,c$. Its gain rows need not be the rows in the [example JSON](../checks/four-probes-fourteen.json). The translation to nonnegative scores and closure rules, the geometric characterization in both directions, and the general higher-dimensional sharpness proofs are written arguments.

**Transposition.** [Dual](TetraStereo/Replication/Dual.lean) constructs continuous maps and homotopies for regions defined by strict bilinear inequalities. [Transpose](TetraStereo/Replication/Transpose.lean) relates these regions to probability vectors on jointly beatable supports. [Words](TetraStereo/Replication/Words.lean) proves that integral nonempty words give the same supports, with explicit rounding and budget estimates. In namespace `Replication.Dual`, for every finite rectangular real matrix $V$, the term

```
word_transpose (V : α → β → ℝ) : WordRealization V ≃ₕ WordRealization (tr V)
```

is a homotopy equivalence. The implementation uses explicit response maps and homotopies. The common-space argument, consequences for Betti numbers and statements about varying margins in the note are separate written arguments.

These statements do not certify later results about minimum probe counts, transition feasibility, prescribed histories, or asymptotic delay. They also do not establish a transfer to a specific experimental data source.

## What was replayed

| Run | Modules in the fresh directory | Peak memory in bytes | Peak swap |
|---|---|---:|---:|
| [Classification](evidence/driver.log) | Basis, Amplify, Ranking, Realize, Recover | 421445632 | 0 |
| [Duality](evidence/transpose.log) | Dual, Transpose, Words | 431865856 | 0 |
| [Product](evidence/cover.log) | Basis, Amplify, Cover, Fast | 409387008 | 0 |
| [Finite budgets](evidence/parity.log) | Contact, Parity | 447725568 | 0 |
| [First wins](evidence/rank.log) | Contact, Parity, Wins, WinRank, Missing | 458035200 | 0 |
| [Parity descent](evidence/descent.log) | Descent | 394997760 | 0 |
| [Fourteen rivals](evidence/fourteen.log) | Descent, Fourteen | 602128384 | 0 |

Each run recorded source hashes, checked the plan, built the listed modules, replayed them individually with Lean's kernel checker and checked the sources again. The 51 distinct axiom inspections across the seventeen files report only members of the standard set `propext`, `Classical.choice`, `Quot.sound`. Basis, Amplify, Contact, Parity and Descent occur in two runs each. The [first five runs](evidence/manifest.sha256), [descent](evidence/descent.sha256) and [fourteen rivals](evidence/fourteen.sha256) have separate manifests covering the sources, configuration, driver and logs. From this directory run

```sh
sha256sum --check evidence/manifest.sha256 evidence/descent.sha256 evidence/fourteen.sha256
```

## Reproducing the seven runs

The [driver](replay.sh) needs a prepared TetraStereo checkout with matching toolchain, manifest, bounded build helper, cached imports, and a Linux user systemd manager with delegated cgroup v2 memory limits. Read the checkout's build instructions first. From that checkout, with this export in its original location, inspect the plans with

```sh
driver=output/replication-reconstruction/lean/replay.sh
bash "$driver" "$PWD" Basis Amplify Ranking Realize Recover
bash "$driver" "$PWD" Dual Transpose Words
bash "$driver" "$PWD" Contact Parity
bash "$driver" "$PWD" Contact Parity Wins WinRank Missing
bash "$driver" "$PWD" Basis Amplify Cover Fast
bash "$driver" "$PWD" Descent
bash "$driver" "$PWD" Descent Fourteen
```

After verifying the selections, the corresponding kernel replays are

```sh
bash "$driver" "$PWD" --run Basis Amplify Ranking Realize Recover
bash "$driver" "$PWD" --run Dual Transpose Words
bash "$driver" "$PWD" --run Contact Parity
bash "$driver" "$PWD" --run Contact Parity Wins WinRank Missing
bash "$driver" "$PWD" --run Basis Amplify Cover Fast
bash "$driver" "$PWD" --run Descent
bash "$driver" "$PWD" --run Descent Fourteen
```

The driver repeats the plan check and verifies an aggregate 3 GiB memory cap with swap disabled before starting the build helper. It leaves a fresh directory under the checkout's ignored scratch area. Missing prerequisites or an unavailable cap should stop the replay. The archive omits compiled dependencies and the checkout's project-specific build helper.
