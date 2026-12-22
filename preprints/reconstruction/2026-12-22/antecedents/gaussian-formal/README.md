# Gaussian flags in Lean

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Research snapshot of 20 December 2026.** The package contains 27 Lean modules and four companion papers. The formalization is partial. It proves mathematical implications over explicit structures, with a separate written argument identifying the structures that arise in [Shtukas over Spec Z](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf). There is no Lean definition of an entire arithmetic object satisfying all the published axioms here.

[Start with The span and the union](../pdf/residue-window.pdf) · [Read the Lean endpoints](TetraStereo/Gaussian/Witness.lean) · [Inspect the replay log](evidence/replay.log)

## Why the coin example matters

The first bit, second bit and parity have independent pairs. Any two recover the same complete report. After normalization each score is standard normal and the three pairs have the same geometric midpoint. This shared subspace puts a joint restriction on what the three observers can span.

* At the median the difference between span rank and intersection rank is at most $2/3$. Ordinary events with the six prescribed single and pair masses give $3/4$. The missing $1/12$ is a lower bound on the failure of distributivity.
* At threshold two even the intersection of all three is unnecessary. Write $p=\overline\Phi(2)$, $q=\overline\Phi(2\sqrt2)$. Any event union exceeds the geometric span by at least $(q-3p^2)/2>0$. This rules out a joint representation preserving the six individual and pair masses and one union. The triple of pair laws by itself has many probability extensions.
* With more reports the discrepancy can approach one. Even an arbitrarily large fixed amount of private Gaussian noise per report leaves that supremum unchanged. In the absence of added noise the leading coefficient of the ordinary expected maximum in units of $\sqrt{\log N}$ is $\sqrt2$, uniformly over all pair-compatible laws. The geometric height has upper coefficient at most one.

The strongest form in §5.2 uses two fixed infinite lists of binary-block reports in the same field object. Even the combined list has independent pairs. At thresholds $a_N=\alpha\sqrt{\log N}$ for $1<\alpha<\sqrt2$, the first $N$ cuts of one list span rank tending to zero and those of the other span rank tending to one. This strengthening is a written proof.

These conclusions concern a particular interpretation of [Question 4](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=55). They do not classify tensor functionals or decide what other kinds of joint data they may encode.

## Formal coverage of the new results

All modules below are in [TetraStereo/Gaussian](TetraStereo/Gaussian). Each printed theorem name can be found in [the dependency reports](evidence/axioms.txt). The namespace generally starts with `Gaussian`.

| Source | What is checked | What enters from outside the proof |
| --- | --- | --- |
| [Readings](TetraStereo/Gaussian/Readings.lean) | Each distinct pair of projective readings permutes all outcomes. Pair masses factor. Prime alphabets give arbitrarily many readings. | The identification of indicator paths and their normalized Gaussian grids via (O1)–(O5). |
| [Median](TetraStereo/Gaussian/Median.lean) | The two bounds $5/6,1/6$, the distributivity identity and the $1/12$ defect. | Modular monotone rank, individual and pair ranks and two common cuts with the six $1/18$ estimates. Their derivation by conditioning is in §3.1. |
| [Tail](TetraStereo/Gaussian/Tail.lean) | For every $a\ge2$ the actual Gaussian density integrals satisfy $3p(a)^2<q(a)$. | No tail estimates are assumed. The densities are explicit real functions. |
| [Obstruction](TetraStereo/Gaussian/Obstruction.lean), [Witness.three](TetraStereo/Gaussian/Witness.lean) | Three pair splittings give the intersection ranks, the strict union gap and impossibility for monotone finitely additive set models. | The three splittings and ranks are supplied by §2. General measurable triples push forward to the eight membership atoms in the written proof. |
| [HeightTest](TetraStereo/Gaussian/HeightTest.lean) | The integrated geometric contrast is negative. The integral of the combined classical sample is nonnegative for any measure. | The former requires the rank, splitting and integrability inputs for all levels above the floor. Linearity identifying the two integrals with contrasts of seven individual finite heights is written in §3. |
| [Count](TetraStereo/Gaussian/Count.lean), [Rates](TetraStereo/Gaussian/Rates.lean), [Amplification](TetraStereo/Gaussian/Amplification.lean), [Witness.many](TetraStereo/Gaussian/Witness.lean) | The second moment bound on arbitrary probability spaces, a finite rank cover bound and the asymptotic difference tending to one. | Size, escape and tail estimates, individual and pair event masses. The chosen lattice data and event data are identified on paper. The height growth and private noise extensions are written proofs. |
| [Depth](TetraStereo/Gaussian/Depth.lean), [Fibre](TetraStereo/Gaussian/Fibre.lean) | An exact sum for local cost, a product sum across places, a finite-window bound and equality of image and kernel errors. | Local tower and map laws. Finite costs use the supremum law, and the global formula uses a summable budget. |
| [Window](TetraStereo/Gaussian/Window.lean), [Readout](TetraStereo/Gaussian/Readout.lean) | Enclosure of finite steps, rank error, convergence at each fixed depth, first-layer scalar convergence and hidden-variable subtraction. | Scale compatibility, purity, rank-nullity, eventual enclosure and left continuity. The transfer to infinite input flags is written. The preparation uses unbounded scales before reduction. |
| [MatrixHeight](TetraStereo/Gaussian/MatrixHeight.lean) | Upper bound and recovery of matrix heights from the single-prime ray slope. | Layer presentations, truncation laws, global approximation and a uniform estimate for changing the local inputs. The simultaneous join and meet argument in §§9.2–9.4 is a written result. |

## Earlier papers and what remains

### [Heights and Gaussian shifts](../pdf/context-and-heights.pdf)

[Heights.lean](TetraStereo/Gaussian/Heights.lean) proves `System.convex_height` directly for integrable antitone cuts with a monotone modular rank. The proof uses exchanges, translation and bounded midpoint convexity. `Geometry.Blocks.disjoint_addition` and `disjoint_orthogonal` use signed layers and chain extensions. `Geometry.Context.invariant` proves the repeated midpoint argument with fresh copies. `System.common_context` combines this with a kernel presentation. `Recovery.recover` takes the left derivative of the filled height, including at atoms. `FreshCut.independent` uses compatible copy grids.

These are the core arguments for [Question 1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=54). The Lean library does not construct all these diagrams from the published partition universe. The full convolution argument, heat evolution, subgradients, allocation and optimization sections of the paper still include written work.

### [Independence by selection and the uniqueness of field objects](../pdf/independence-by-selection.pdf)

* [Selection.lean](TetraStereo/Gaussian/Selection.lean) treats compact convex tables, selection via minimal stable faces, lifting through submodule diagrams, extremality, variance, uniqueness criteria, optimization and regular Borel barycentres. The hypotheses include the table space and its realizations or conditioning structure. The module does not instantiate the entire field-object class.
* [Ambient.lean](TetraStereo/Gaussian/Ambient.lean) proves weighted product, midpoint, separation and cardinality arguments with abstract rank and representation data. Completing these into objects with all field, action, local and arithmetic laws is a separate task.
* [Parity.lean](TetraStereo/Gaussian/Parity.lean) proves the two-bit permutation, opposite signed scores in the pairing calculus, median diamond, graph and matrix encoding results given the specified chart, cuts and comparison data. Signed median spaces in this module differ from the unsigned median cuts in the new note.
* [Replication.lean](TetraStereo/Gaussian/Replication.lean) proves the harmonic approximation, a Lindeberg estimate from tail decay, cut and column error control and a joint cluster point argument. A triangular-array central limit theorem and the path-specific realization in the field models are outside its scope.

### [The geometry at one prime](../pdf/one-prime.pdf)

* [Local](TetraStereo/Gaussian/Local.lean) derives cancellation, slopes, increments, saturation, finite construction estimates and cut extraction from the lattice tower, matrix maps and approximation data. [Rays](TetraStereo/Gaussian/Rays.lean), [Assembly](TetraStereo/Gaussian/Assembly.lean), [FiniteRays](TetraStereo/Gaussian/FiniteRays.lean) and [Profiles](TetraStereo/Gaussian/Profiles.lean) prove comparison, convergence, profile and limiting distance results with explicit hypotheses on the levels, truncations, continuity and distance integral.
* [Reduction](TetraStereo/Gaussian/Reduction.lean) handles rational kernel generators and denominator clearing, entropy bounds, costs, hidden variables, reduction summability and finite-depth estimates. It assumes the indicated specialization diagrams and requires the comparison only on the distinguished kernel. Instantiation of every diagram from (A4)–(A6) remains external.
* [Product](TetraStereo/Gaussian/Product.lean) aggregates a supplied family of grid comparisons. The abstract grid assumption alone can encode the desired scalar inequality by constant functions. This module cannot serve as a proof of the random rounding construction. [Transport](TetraStereo/Gaussian/Transport.lean) independently proves a quadratic integral estimate for ordered profiles from comparisons at every pair of levels. It does not construct the ordered profiles or establish those comparisons for every model.

The exact unrestricted pairing of a bit with its AND with a second bit remains unresolved. Parity and AND give different mathematical questions. Neither existence of a new absolute shtuka nor a complete answer about uniqueness, tensor realization or arithmetic compatibility is claimed. Earlier papers describe their verification status at the time of writing. This guide records the later formal work.

## Reproduction

The replay uses a prepared TetraStereo checkout with its existing matching Lean 4.28.0 toolchain, Mathlib cache, Python 3, Git, Bash, a user systemd manager and cgroup v2. The bounded helper used here has SHA-256 `193d48439b501ca2d440eb390e82851baffd589d9773cfe63822ebe03d999f1c`. The checkout and dependency caches are external prerequisites. Read the checkout's `docs/BUILDING.md` before running any build.

From this directory set `root` to the absolute path to that checkout. With the package in its original location the following commands work directly.

```bash
root="$(realpath ../..)"
sha256sum --check SHA256SUMS
bash replay.sh "$root" --run Ambient Amplification Assembly Count Depth Fibre FiniteRays HeightTest Heights Local MatrixHeight Median Obstruction Parity Product Profiles Rates Rays Readings Readout Reduction Replication Selection Tail Transport Window Witness
```

The script uses a fresh isolated source tree under the checkout's `tmp/`. It checks the manifest, local imports, cached dependencies and bounded plan, then runs the selected build and `leanchecker` in a process-tree scope with a 5 GiB memory limit and no swap. The helper builds one listed target at a time. A plan alone omits `--run`. The `--test` option only elaborates. Include all local imports for a subset run.

[The full replay](evidence/replay.log) records the isolated path, input hashes, memory limits, target list, elaboration, replay, axiom reports and byte comparisons. The [deduplicated reports](evidence/axioms.txt) are selected endpoints. Independent kernel replay checks the modules against their imported dependencies. It cannot check the mathematical identification of an abstract hypothesis with an intended external object.
