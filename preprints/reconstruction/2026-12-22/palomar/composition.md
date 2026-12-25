# Graviterra · One more copy. How independent tests reveal hidden generators

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 25 December 2026

[Paper 4](../composition/article.pdf) · [Coverage](../COVERAGE.md) · [Series](README.md) · [Source digests](composition.sha256)

The paper and its formal supplements have 590 compared declarations in 65 projects. Each declaration below links directly to its proof source. The independent statement files specify the complete hypotheses.

## Formal supplement of 25 December

For $k$ strictly exposed two-probe profiles, the [erasure theorem](#the-exact-cost-of-erasures-in-two-probe-reconstruction) gives the exact price of losing readings. If $m$ words suffice optimally to force every profile, $m+kt$ are necessary and sufficient to survive the loss of any $t$ readings.

## Formal supplements of 24 December

These results extend the [published article](https://hexagonmath.org/2612.06669v1). The publication files are unchanged.

**Two-probe bounds.** Let each score row lie in the integer rectangle $[0,U]\times[0,V]$. A test uses nonnegative integer counts $(x,y)$ of positive cost $x+y$. A candidate wins if its dot product strictly exceeds every rival’s. The possible least-cost wins with $x,y>0$ are exactly the coprime pairs with $x\le V$ and $y\le U$. Two of the rivals certify each such minimum. For $U=V=H\ge 2$, the least budget that decides permanent blockage for every table is $2H-1$. In the reverse direction, take a finite list of real gain rows and a budget $N$. To realize every candidate-versus-rival comparison with one shared candidate and nonnegative integer scores, preserving both strict signs and breaking ties against the candidate, the [sharp universal score cap](#sharp-stabilization-and-integer-realization-for-two-probes) is $2\max(N,2N-3)$.

**Second-best lattice points.** Take one digit per parity class in $\mathbb Z^d$. Assume the hull contains no other lattice points. Suppose integer linear forms are nonnegative on these digits and all are strictly positive at just one digit $q$. Among lattice points where every form is strictly positive, an integer linear cost strictly maximized at $q$ on the digits is uniquely minimized at $q$. Every second minimizer is a cheapest feasible reflection $2q-a$ with digit $a\ne q$, and every such cheapest reflection is a second minimizer. This [finite search](#parity-transversals-and-the-second-optimum-in-open-lattice-cones) uses at most $2^d-1$ candidates. If the gap to the next optimum is $\delta$, any feasible point with excess cost below $2^n\delta$ reaches $q$ in $n$ steps, each replacing a point by its midpoint with the digit of the same parity. For every depth there is an example where the conclusion fails at equality.

**Budget increases.** Suppose least generating subsets exist at two budgets. Each newly indispensable label needs a new normalized count vector. One integer score table attains this upper bound for every interval up to a chosen horizon. For two probes and a step from $n-1$ to $n$ with $n\ge 2$, every increase from zero through Euler’s $\varphi(n)$ occurs. For example, at cost 6 the maximum is 2, and at cost 7 it is 6. See [the construction](#sharp-jumps-of-least-generators-under-budgeted-additive-tests).

**Panel stability.** Take $k$ profiles in dimension at least two, each winning strictly at some positive integral query. For a panel that determines the score against up to $m>k$ profiles, let $u$ count profiles with no strict win on an all-positive query in that panel. The panel uses at least $(m+1-k)u$ queries above the optimum for that score and capacity. A panel with fewer than $m+1-k$ extra queries works against every finite rival family. The threshold is attained for one profile in dimension $m+1$ for each $m\ge 2$. The [cyclic bounds](#stability-and-sharp-cyclic-bounds-for-determining-panels) also give integral realizations of both extrema, each with a single panel optimal at every spare capacity.

**Feasible prices.** The [budget comparison](#the-least-determining-budget-and-decoding-from-any-full-clique) includes the minimum for a requirement only if some direction meets it. The theorem `prices_attained` proves that every listed price is the cost of a direction meeting its requirement, even if other requirements are infeasible.

## Simple top edges in the original lattice

[04-adapter](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-adapter) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-adapter/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-adapter/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-adapter/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-adapter/verification/checker.log)

- [`Graviterra.Adapter.support_of_edges`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-adapter/TetraStereo/Incident.lean)
- [`Graviterra.Adapter.adapt_edges`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-adapter/TetraStereo/Adapter.lean)

## Sharp jumps of least generators under budgeted additive tests

[04-additive](https://github.com/graviterra/reconstruction-proofs/tree/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/verification/checker.log)

**Unrestricted reconstruction.** On a finite label set, take a nonempty family of real tests $s_t$ that separates labels and is closed under pointwise addition. At test $t$, a subset $A$ reports $\{v\in\mathbb R\mid\exists a\in A,\ v\le s_t(a)\}$, which is empty for $A=\varnothing$. Its observation hull consists of all labels whose scores belong to the reported sets at every test. Two subsets give identical observations exactly when their [hulls agree](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/Challenge.lean#L127-L129), equivalently when they have the [same strict winners](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/Challenge.lean#L137-L139). A strict winner uniquely maximizes some test within its own subset. These winners are the [extreme points of the hull](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/Challenge.lean#L133-L135) and form the [least subset under inclusion](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/Challenge.lean#L141-L144) preserving all observations. With a finite budget, the available tests may fail to be closed under addition. The jump bounds compare budgets at which least generators exist.

- [`Graviterra.Layers.least_iff`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Layers.lean)
- [`Graviterra.Layers.layer_bound`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Layers.lean)
- [`Graviterra.Layers.quadratic_gap`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Layers.lean)
- [`Graviterra.Layers.all_layers_sharp`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Layers.lean)
- [`Graviterra.Layers.select_jump`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Layers.lean)
- [`Graviterra.Layers.jump_iff`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Layers.lean)
- [`Graviterra.Layers.primitive_divides`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Layers.lean)
- [`Graviterra.Layers.first_iff`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Layers.lean)
- [`Graviterra.Layers.two_probe_count`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Layers.lean)
- [`Graviterra.Layers.two_probe_jump`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Layers.lean)
- [`Graviterra.Layers.opening_iff`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Layers.lean)
- [`Replication.additive_exp`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Additive.lean)
- [`Replication.additive_antiExchange`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Additive.lean)
- [`Replication.additive_missing_empty`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Additive.lean)
- [`Replication.additive_classification`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Additive.lean)
- [`Replication.seen_iff_hull`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Additive.lean)
- [`Replication.winner_iff_extreme`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Additive.lean)
- [`Replication.reconstruction`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Additive.lean)
- [`Replication.winning_generator`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Additive.lean)
- [`Graviterra.Opening.opening_witnesses`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Opening.lean)
- [`Graviterra.Opening.opening_hidden`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Opening.lean)
- [`Graviterra.Opening.generators`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Opening.lean)
- [`Graviterra.Opening.forced_three_five`](https://github.com/graviterra/reconstruction-proofs/blob/19fb24a74b72a445895a92bc0326f9a46cd83014/04-additive/TetraStereo/Opening.lean)

## Independent biased blocks in a band of affordable supports

[04-biased](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/verification/checker.log)

- [`Graviterra.Uniform.Biased.miss_iff`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.singles_iff`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.miss_ratio`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.single_ratio`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.singleton_probability`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.exclusion`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.no_single`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.binomial`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.cost`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.escape`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.power`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.power_exp`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.loss_bound`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.explicit`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.retain`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.lower`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)
- [`Graviterra.Uniform.Biased.full_band`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-biased/TetraStereo/Biased.lean)

## Sharp maximum and two-sided panel bounds with spare capacity

[04-bounds](https://github.com/graviterra/reconstruction-proofs/tree/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/verification/checker.log)

- [`Graviterra.LinearBound.real_bound`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Polytope.lean)
- [`Graviterra.Facets.Polar.polar_vertices`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Polar.lean)
- [`Graviterra.Facets.Polar.panel_hull`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Needed.lean)
- [`Graviterra.Facets.Polar.needed_below`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Needed.lean)
- [`Graviterra.Facets.Polar.enclose`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Enclose.lean)
- [`Graviterra.Facets.bounds`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Spectrum.lean)
- [`Graviterra.Facets.facet_interval`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Spectrum.lean)
- [`Graviterra.Facets.panel_interval`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Spectrum.lean)
- [`Graviterra.Facets.dual_bound`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Inclusion.lean)
- [`Graviterra.Facets.mandatory`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Inclusion.lean)
- [`Graviterra.Facets.attain`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/SpareMoment.lean)
- [`Graviterra.Facets.attain_integral`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Whole.lean)
- [`Graviterra.Facets.integral_max`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Maximum.lean)
- [`Graviterra.Facets.spare_maximum`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Maximum.lean)
- [`Graviterra.Facets.hundred_profiles`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Maximum.lean)
- [`Graviterra.Facets.spare_plane`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-bounds/TetraStereo/Maximum.lean)

## The least determining budget and decoding from any full clique

[04-budgets](https://github.com/graviterra/reconstruction-proofs/tree/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/verification/checker.log)

- [`Graviterra.Budgets.full_iff`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/BudgetRank.lean)
- [`Graviterra.Budgets.rank_necessary`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/BudgetRank.lean)
- [`Graviterra.Budgets.eventual_ready`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/BudgetRank.lean)
- [`Graviterra.Budgets.joint_equality`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/Clique.lean)
- [`Graviterra.Budgets.has_clique`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/Clique.lean)
- [`Graviterra.Budgets.clique_assignment`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/Clique.lean)
- [`Graviterra.Budgets.decode_any`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/Clique.lean)
- [`Graviterra.Budgets.doubled_suffices`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/Clique.lean)
- [`Graviterra.Budgets.least_budgets`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/Clique.lean)
- [`Graviterra.Budgets.primitive_minimum`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/Spare.lean)
- [`Graviterra.Budgets.prices_attained`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/Spare.lean)
- [`Graviterra.Budgets.prices_finite`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/Spare.lean)
- [`Graviterra.Budgets.spare_at`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/Spare.lean)
- [`Graviterra.Budgets.spare_budget`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-budgets/TetraStereo/Spare.lean)

## The sharp first-win tradeoff and the parity ceiling

[04-ceiling](https://github.com/graviterra/reconstruction-proofs/tree/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/verification/checker.log)

- [`Graviterra.Extension.one_more`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/Extension.lean)
- [`Graviterra.Extension.raise_many`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/Extension.lean)
- [`Graviterra.Extension.four_starts`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/Extension.lean)
- [`Graviterra.Extension.realize`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/Extension.lean)
- [`Graviterra.Extension.all_ranks`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/Extension.lean)
- [`Graviterra.Extension.seed_four`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/SeedFour.lean)
- [`Graviterra.Extension.fourteen_offsets`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/SeedFour.lean)
- [`Graviterra.Extension.seed_two`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/SeedTwo.lean)
- [`Graviterra.Extension.rank_two`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/RankTwo.lean)
- [`Graviterra.Extension.rank_three`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/RankThree.lean)
- [`Graviterra.Ceiling.dyadic`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/Dyadic.lean)
- [`Graviterra.Ceiling.configurations`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/Combined.lean)
- [`Graviterra.Ceiling.maximal_offsets`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/Maximal.lean)
- [`Graviterra.Ceiling.eventual`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/Maximal.lean)
- [`Graviterra.Ceiling.ceiling_upper`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/Combined.lean)
- [`Graviterra.Ceiling.sharp_rank`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-ceiling/TetraStereo/Proof.lean)

## Anchor mixtures and costs imply the cell tests

[04-cell](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-cell) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-cell/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-cell/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-cell/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-cell/verification/checker.log)

- [`Graviterra.Sieve.total_bound`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-cell/TetraStereo/PriceCell.lean)
- [`Graviterra.Sieve.price_bound`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-cell/TetraStereo/PriceCell.lean)
- [`Graviterra.Sieve.mixed_or_anchor`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-cell/TetraStereo/PriceCell.lean)
- [`Graviterra.Sieve.cell`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-cell/TetraStereo/PriceCell.lean)
- [`Graviterra.Sieve.possible`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-cell/TetraStereo/PriceCell.lean)

## Counting the enumeration and price rejections at edge indices two through six

[04-census](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-census) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-census/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-census/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-census/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-census/verification/checker.log)

- [`Graviterra.Sieve.interval_count`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-census/TetraStereo/Interval.lean)
- [`Graviterra.Sieve.layer_census`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-census/TetraStereo/Total.lean)

## Disjoint pair sums and optimal point certificates

[04-certificate](https://github.com/graviterra/reconstruction-proofs/tree/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/verification/checker.log)

- [`Graviterra.PairSums.pairing`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Pairing.lean)
- [`Graviterra.PairSums.compressed`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Pairing.lean)
- [`Graviterra.Lift.positiveSpan`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.exposing`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.select`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.projected`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.counts`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.lower`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.unpaired`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.positiveLift`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.independent`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.certificates`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.oneProbe`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.coordinates`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)
- [`Graviterra.Lift.verify`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-certificate/TetraStereo/Lift.lean)

## Independent composition, decoding panels and first wins

[04-composition](https://github.com/graviterra/reconstruction-proofs/tree/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/verification/checker.log)

**When does a tie count?** In §9 a word is a vector of nonnegative integer counts. Its cost is their sum. A profile’s score is its dot product with the word. The doubling theorem uses the first budget at which every profile meets two conditions. It must win strictly at least once. The words on which it attains the maximum, including ties, must span the space. Both tests use words of positive cost within the budget.

For each integer $n\ge 12$ the example uses two lists of six profiles in four dimensions. In each list the two extra profiles tie for the maximum at $(0,0,0,1)$. They score zero and the four common profiles score $-2$. Each extra profile first wins strictly at cost $n$. By then the spanning condition holds for every profile in both lists. The two lists give the same maximum on every word of cost below $2n$. At $(1,1,0,2n-2)$ their maxima are $2$ and $0$.

- [`Replication.antiExchange_iff_leastBases`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Classification.lean)
- [`Replication.independent_iff_antiExchange`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Classification.lean)
- [`Graviterra.Panels.forced_iff`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Panels.lean)
- [`Graviterra.Panels.positive_certificate`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Panels.lean)
- [`Graviterra.Panels.doubled`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Panels.lean)
- [`Graviterra.Panels.rank_budget`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Proof.lean)
- [`Graviterra.Panels.fourteen_rivals`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Proof.lean)
- [`Graviterra.Capacity.capacity`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Capacity.lean)
- [`Graviterra.Capacity.no_ties_lower`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Capacity.lean)
- [`Graviterra.Capacity.spare_iff`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Capacity.lean)
- [`Graviterra.Capacity.spare_root_two`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Capacity.lean)
- [`Graviterra.Capacity.tangent`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Capacity.lean)
- [`Graviterra.Capacity.needed`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Capacity.lean)
- [`Graviterra.Double.cutoff`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Sharp.lean)
- [`Graviterra.Double.common`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Sharp.lean)
- [`Graviterra.Double.extra`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Sharp.lean)
- [`Graviterra.Double.sign_winner`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-composition/TetraStereo/Sharp.lean)

## The three smooth tables and the determinant gap for fourteen contacts

[04-conclusion](https://github.com/graviterra/reconstruction-proofs/tree/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-conclusion) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-conclusion/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-conclusion/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-conclusion/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-conclusion/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-conclusion/verification/checker.log)

- [`Graviterra.Adapter.no_origin`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-conclusion/TetraStereo/NoOrigin.lean)
- [`Graviterra.Adapter.simple_gap`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-conclusion/TetraStereo/Conclusion.lean)
- [`Graviterra.Adapter.simple_alternative`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-conclusion/TetraStereo/Conclusion.lean)

## Counting the ordered smooth tops and the parity certificates

[04-counts](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-counts) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-counts/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-counts/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-counts/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-counts/verification/checker.log)

- [`Graviterra.Simple.slot_tally`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-counts/TetraStereo/Tally.lean)
- [`Graviterra.Smooth.box_tally`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-counts/TetraStereo/Tally.lean)

## Stability and sharp cyclic bounds for determining panels

[04-cyclic](https://github.com/graviterra/reconstruction-proofs/tree/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/verification/checker.log)

- [`Graviterra.Cyclic.defect_bound`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Universal.lean)
- [`Graviterra.Cyclic.capacity_gap`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Universal.lean)
- [`Graviterra.Cyclic.gap_attained`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Universal.lean)
- [`Graviterra.Cyclic.uniform_extrema`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Universal.lean)
- [`Graviterra.Cyclic.budget_frontier`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Universal.lean)
- [`Graviterra.Cyclic.even`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.odd`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.scaled_even`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.endpoint`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.simplex`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.count_mono`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.count_growth`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.count_lower`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.threshold_one`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.specified`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.inverse`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.threshold_iff`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.growth`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.mono`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.subadd`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.upper`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.saturation`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.search_bound`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.planar_count`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.planar`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.planar_inputs`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.spatial_count`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.spatial`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.middle_inputs`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.four_count`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.four_inverse`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.four_root`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.four_inputs`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.hundred`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.sandwich`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.polynomial`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.threshold_order`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.spare_order`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)
- [`Graviterra.Cyclic.spare_small`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-cyclic/TetraStereo/Cyclic.lean)

## A finite decoder for numerical profiles

[04-decoder](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/verification/checker.log)

- [`Graviterra.Decoder.prefix_words`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.prefix_axes`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.vertex_unique`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.finite_vertices`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.vertex_test`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.vertex_bound`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.vertex_extension`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.exposes`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.pool_safe`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.avoid_vertex`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.realization`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.avoids`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.forced_iff`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.forced_basis`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.determines_iff`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.decode`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.common_envelope`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.unrestricted`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.unrestricted_pool`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)
- [`Graviterra.Decoder.decoder`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-decoder/TetraStereo/Decoder.lean)

## The first drop and recovery with four probes

[04-drop](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-drop) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-drop/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-drop/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-drop/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-drop/verification/checker.log)

- [`Graviterra.Four.four_upper`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-drop/TetraStereo/Dip.lean)
- [`Graviterra.Four.witnessed`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-drop/TetraStereo/Bounds.lean)
- [`Graviterra.Four.first_drop`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-drop/TetraStereo/Bounds.lean)
- [`Graviterra.Four.at5`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-drop/TetraStereo/Check5.lean)
- [`Graviterra.Four.recovery`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-drop/TetraStereo/Extended.lean)

## Simultaneous next wins, normalized frequencies and affine rank

[04-early](https://github.com/graviterra/reconstruction-proofs/tree/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/verification/checker.log)

**Which victories must occur together?** A rival blocks a strict root win by tying or beating the root. A minimal premise blocks every word of cost $1$ through $N$, and deleting any rival permits a strict root win on some such word. The largest possible number of rivals on $d$ probes is $H(d,N)$.

For $J(d,N)$, Lean’s `Exits` requires each rival to beat the root strictly on a word of cost $1$ through $N$ where the root strictly beats every other rival. The root must also beat all rivals strictly on some word of cost $N+1$. Section 10 allows a rival’s outright victory and its deletion witness to be different words. The requirements can differ for a fixed table. The [strictification argument](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Extremal.lean#L38-L60) preserves the number of rivals while allowing their scores to change. Raise every rival’s scores by a sufficiently small positive amount. On each deletion witness, the deleted rival now beats the root even if they previously tied. The root’s strict wins over the other rivals there and over all rivals at the chosen next word persist because only finitely many strict inequalities need to be preserved.

When $1\le N<d$, one table of nonnegative integer scores attains $J(d,N)=H(d,N)$ and gives the root a strict win on every word using $N+1$ distinct probes once each.

- [`Graviterra.Uniform.simultaneous_extension`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/AllWins.lean)
- [`Graviterra.Uniform.maximum_attained`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/AllWins.lean)
- [`Graviterra.Uniform.simultaneous_natural`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/AllWins.lean)
- [`Graviterra.Uniform.single_probe_permanent`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/AllWins.lean)
- [`Graviterra.Uniform.single_probe_exact`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/AllWins.lean)
- [`Graviterra.Uniform.mass_rank`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/Affine.lean)
- [`Graviterra.Uniform.winning_layer`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/Affine.lean)
- [`Graviterra.Uniform.affine_penalty`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/Affine.lean)
- [`Graviterra.Uniform.frequency_normalized`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/Frequency.lean)
- [`Graviterra.Uniform.frequency_score`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/Frequency.lean)
- [`Graviterra.Uniform.normalize_iff`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/Frequency.lean)
- [`Graviterra.Uniform.frequency_hull`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/Frequency.lean)
- [`Graviterra.Uniform.frequency_maximum`](https://github.com/graviterra/reconstruction-proofs/blob/a35cb2cdc598f8cfdb7e5fad11dae9438172dd0f/04-early/TetraStereo/Frequency.lean)

## Exact four-probe extrema at budgets eight through eleven

[04-exact](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/verification/checker.log)

- [`Graviterra.Four.upper_eight`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/TetraStereo/Final.lean)
- [`Graviterra.Four.at_eight`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/TetraStereo/Final.lean)
- [`Graviterra.Four.upper_nine`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/TetraStereo/Final.lean)
- [`Graviterra.Four.at_nine`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/TetraStereo/Final.lean)
- [`Graviterra.Four.upper_ten`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/TetraStereo/Final.lean)
- [`Graviterra.Four.at_ten`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/TetraStereo/Final.lean)
- [`Graviterra.Four.upper_eleven`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/TetraStereo/Final.lean)
- [`Graviterra.Four.at_eleven`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/TetraStereo/Final.lean)
- [`Graviterra.Four.all_four`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-exact/TetraStereo/Final.lean)

## Sharp margins, permanent premises and the cost of certifying a point

[04-extrema](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/verification/checker.log)

- [`Graviterra.MissedWin.attained`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.MissedWin.width_attained`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.MissedWin.sharp`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.MissedWin.center`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.MissedWin.exactDesign`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.MissedWin.saturation`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.MissedWin.permanent`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.MissedWin.permanentBound`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.MissedWin.permanentSupport`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.MissedWin.permanentTight`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.PrefixPanel.ordinary`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.PrefixPanel.realizes`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)
- [`Graviterra.PrefixPanel.prefixSharp`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-extrema/TetraStereo/Proof.lean)

## One spare profile, the downward hull and the exact facet cost

[04-facets](https://github.com/graviterra/reconstruction-proofs/tree/03968853b825fec266201037565d682025ca0ca7/04-facets) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/verification/checker.log)

- [`Graviterra.Facets.remove_strict`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Proof.lean)
- [`Graviterra.Facets.upper`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Proof.lean)
- [`Graviterra.Facets.lower`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Proof.lean)
- [`Graviterra.Facets.sharp`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Proof.lean)
- [`Graviterra.Facets.reduce`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Facets.lean)
- [`Graviterra.Facets.indexed`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Facets.lean)
- [`Graviterra.Facets.finite_facets`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Facets.lean)
- [`Graviterra.Facets.facet_cost`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Facets.lean)
- [`Graviterra.Facets.all_facets`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Facets.lean)
- [`Graviterra.Facets.downward`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Hull.lean)
- [`Graviterra.Facets.vertices_subset`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Hull.lean)
- [`Graviterra.Facets.vertices`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Hull.lean)
- [`Graviterra.Facets.extend_face`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Radial.lean)
- [`Graviterra.Facets.facets_iff`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Radial.lean)
- [`Graviterra.Facets.spare_facets`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Radial.lean)
- [`Graviterra.Facets.cuts_finite`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Radial.lean)
- [`Graviterra.Facets.panel_iff_normals`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Radial.lean)
- [`Graviterra.Facets.exact_price`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Radial.lean)
- [`Graviterra.Facets.expose_vertex`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-facets/TetraStereo/Radial.lean)

## The determinant gap for simple tops through budget 29

[04-geometric](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-geometric) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-geometric/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-geometric/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-geometric/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-geometric/verification/checker.log)

- [`Graviterra.Pivot.index_one`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-geometric/TetraStereo/Geometric.lean)
- [`Graviterra.Pivot.edge_gap`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-geometric/TetraStereo/Geometric.lean)

## Parity transversals and the second optimum in open lattice cones

[04-grids](https://github.com/graviterra/reconstruction-proofs/tree/03968853b825fec266201037565d682025ca0ca7/04-grids) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/verification/checker.log)

- [`Graviterra.Grids.future`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Grids.lean)
- [`Graviterra.Grids.sizes`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Grids.lean)
- [`Graviterra.Grids.examples`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Grids.lean)
- [`Graviterra.Grids.fifth`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Grids.lean)
- [`Graviterra.Grids.every_win`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Grids.lean)
- [`Graviterra.Basins.weighted`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.cycle_hull`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.rigid_of_exposed`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.empty_iff`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.unique_code`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.coding_iff`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.trapped_lattice`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.win_code`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.simultaneous`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.reflection`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.second_iff`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.window`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.Basins.sharp_window`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.GridApplication.cube_rule`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.GridApplication.mass_top`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.GridApplication.cube_seed`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)
- [`Graviterra.GridApplication.cube_optimizer`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-grids/TetraStereo/Basins.lean)

## Integral heights in the quotient geometry of a simple top

[04-height](https://github.com/graviterra/reconstruction-proofs/tree/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/verification/checker.log)

- [`Graviterra.Height.balance`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.coordinate_injective`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.uniform`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.cyclic`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.anchor_bounds`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.carries_two`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.carry_identity`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.height_bound`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.strict_bound`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.small_bound`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.index_formula`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.integral_index`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.index_cap`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Height.lean)
- [`Graviterra.Height.descend`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Geometry.lean)
- [`Graviterra.Height.simplex`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Geometry.lean)
- [`Graviterra.Height.top_large`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Geometry.lean)
- [`Graviterra.Height.frame`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Geometry.lean)
- [`Graviterra.Height.simple_bound`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Geometry.lean)
- [`Graviterra.Height.cost_bound`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Geometry.lean)
- [`Graviterra.Height.simple_index`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-height/TetraStereo/Geometry.lean)

## The simple-top index in arbitrary integral coordinates

[04-index](https://github.com/graviterra/reconstruction-proofs/tree/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/verification/checker.log)

- [`Graviterra.EdgeIndex.card_cosets`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/TetraStereo/ResidueIndex.lean)
- [`Graviterra.EdgeIndex.class_iff`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/TetraStereo/ResidueIndex.lean)
- [`Graviterra.EdgeIndex.residue_equiv`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/TetraStereo/ResidueIndex.lean)
- [`Graviterra.EdgeIndex.residue_card`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/TetraStereo/ResidueIndex.lean)
- [`Graviterra.EdgeIndex.simple_determinant`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/TetraStereo/Bridge.lean)
- [`Graviterra.EdgeIndex.simple_cap`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/TetraStereo/Bridge.lean)
- [`Graviterra.EdgeIndex.top_first`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/TetraStereo/Normalize.lean)
- [`Graviterra.EdgeIndex.index_obstruction`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/TetraStereo/Normalize.lean)
- [`Graviterra.EdgeIndex.index_bound`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-index/TetraStereo/Normalize.lean)

## Interior and real polar width of the first-win body

[04-interior](https://github.com/graviterra/reconstruction-proofs/tree/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/verification/checker.log)

- [`Graviterra.FirstWin.support_order`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/DualInterior.lean)
- [`Graviterra.FirstWin.contacts_many`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/DualInterior.lean)
- [`Graviterra.FirstWin.dual_digits`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/DualInterior.lean)
- [`Graviterra.FirstWin.lattice_vanish`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/DualInterior.lean)
- [`Graviterra.FirstWin.dual_positive`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/DualInterior.lean)
- [`Graviterra.FirstWin.span_contacts`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/ConeInterior.lean)
- [`Graviterra.FirstWin.cone_interior`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/ConeInterior.lean)
- [`Graviterra.FirstWin.cone_interior_of_span`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/ConeInterior.lean)
- [`Graviterra.FirstWin.grid_contacts`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/GridSpan.lean)
- [`Graviterra.FirstWin.interior_body_subset_slab`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/BodyInterior.lean)
- [`Graviterra.FirstWin.body_boundary`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/BodyInterior.lean)
- [`Graviterra.FirstWin.compact_lifts`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/BodyCompact.lean)
- [`Graviterra.FirstWin.first_win_body`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/FirstBody.lean)
- [`Graviterra.FirstWin.polar_test`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/RealWidth.lean)
- [`Graviterra.FirstWin.real_width`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/RealWidth.lean)
- [`Graviterra.FirstWin.polar_compact`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/PolarRange.lean)
- [`Graviterra.FirstWin.polar_interval`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/PolarRange.lean)
- [`Graviterra.FirstWin.polar_by_contacts`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/PolarRange.lean)
- [`Graviterra.FirstWin.width_interval`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-interior/TetraStereo/PolarRange.lean)

## Excluding simple tops of indices two through six in canonical coordinates

[04-joined](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-joined) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-joined/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-joined/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-joined/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-joined/verification/checker.log)

- [`Graviterra.Join.weighted_exclusion`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-joined/TetraStereo/Joined.lean)

## Uniform asymptotics of minimal finite premises

[04-limits](https://github.com/graviterra/reconstruction-proofs/tree/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/verification/checker.log)

- [`Graviterra.Uniform.budget`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Uniform.lean)
- [`Graviterra.Uniform.basic`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Uniform.lean)
- [`Graviterra.Uniform.le_H`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Uniform.lean)
- [`Graviterra.Uniform.le_J`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Uniform.lean)
- [`Graviterra.Uniform.upper`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Uniform.lean)
- [`Graviterra.Uniform.certify`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Uniform.lean)
- [`Graviterra.Uniform.early`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Uniform.lean)
- [`Graviterra.Uniform.separate`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Uniform.lean)
- [`Graviterra.Uniform.hullBound`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Uniform.lean)
- [`Graviterra.Uniform.thin_of_premise`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Uniform.lean)
- [`Graviterra.Uniform.characterization`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Uniform.lean)
- [`Graviterra.Uniform.cube`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Cube.lean)
- [`Graviterra.Uniform.commonMixed`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Band.lean)
- [`Graviterra.Uniform.common`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Band.lean)
- [`Graviterra.Uniform.blocks`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Band.lean)
- [`Graviterra.Uniform.top`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Band.lean)
- [`Graviterra.Uniform.one`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Band.lean)
- [`Graviterra.Uniform.two_lower`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Band.lean)
- [`Graviterra.Uniform.two`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Band.lean)
- [`Graviterra.Uniform.random_band`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Random.lean)
- [`Graviterra.Uniform.uniform`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Limit.lean)
- [`Graviterra.Uniform.exponential`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Limit.lean)
- [`Graviterra.Uniform.transition`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Profile.lean)
- [`Graviterra.Uniform.below_half`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Profile.lean)
- [`Graviterra.Uniform.fixed`](https://github.com/graviterra/reconstruction-proofs/blob/4508c840f8f8f93bc218ba7a3b4a4445a78f3465/04-limits/TetraStereo/Profile.lean)

## Sharp spare-capacity minima with nonnegative integer profiles

[04-minimum](https://github.com/graviterra/reconstruction-proofs/tree/03968853b825fec266201037565d682025ca0ca7/04-minimum) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/verification/checker.log)

- [`Graviterra.Sweep.sweep`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Sweep.lean)
- [`Graviterra.Sweep.transform`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Transform.lean)
- [`Graviterra.Sweep.slopes`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Slope.lean)
- [`Graviterra.Sweep.count_slice`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/CountSlice.lean)
- [`Graviterra.Sweep.region_words`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Row.lean)
- [`Graviterra.Facets.improve`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Attainment.lean)
- [`Graviterra.Facets.attainment`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Attainment.lean)
- [`Graviterra.Sweep.trim`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Trim.lean)
- [`Graviterra.Facets.transfer`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Transfer.lean)
- [`Graviterra.Facets.whole_basis`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/IntegralAttainment.lean)
- [`Graviterra.Facets.transfer_whole`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/IntegralAttainment.lean)
- [`Graviterra.Facets.fill_gaps`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Gap.lean)
- [`Graviterra.Facets.spare_minimum`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Gap.lean)
- [`Graviterra.Facets.integer_panel`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Gap.lean)
- [`Graviterra.Facets.integer_minimum`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-minimum/TetraStereo/Gap.lean)

## Sharp stabilization and integer realization for two probes

[04-natural](https://github.com/graviterra/reconstruction-proofs/tree/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/verification/checker.log)

**Five comparisons for any finite set of probes (Paper 4, §§10–12).** A word gives a nonnegative integer count for each probe. Its cost is the sum of its counts and must be positive. Each row scores by dot product with the word. The candidate wins if it strictly beats every rival. Blockage through $N$ means that on each word of cost at most $N$ some rival ties or beats the candidate. The rival can vary with the word.

**One integer table.** For any finite family of real gains (candidate minus rival), `natural` gives nonnegative integer rows with one shared candidate. Through $N$ it preserves strict wins and losses against each rival and turns every tie into a loss for the candidate. Comparisons between rivals are unrestricted.

Suppose the rivals block through $N$ and deleting any one lets the candidate win through $N$. On the word witnessing that deletion, only the omitted rival could have blocked the candidate. Applying the construction through $N+1$ gives `realize`. Some rival now strictly beats the candidate on each word through $N$. Each rival has a word through $N$ on which it beats the candidate and the candidate strictly beats all the others. Every original win against all rivals at cost $N+1$ survives in this same table. The hypotheses do not require any such win.

**One set of weights.** For a nonempty finite family of real rival rows, permanent blockage is equivalent to one convex combination of the rivals dominating the candidate coordinatewise (`domination`). Equivalently, the same weighted average of the gains is nonpositive in every coordinate (`permanent`). For example, the average of $(2,0)$ and $(0,2)$ blocks $(1,1)$ forever, although neither rival dominates it alone.

For each fixed finite real table, `stabilize` supplies a budget $B$ such that at every $m\ge B$, blockage through $m$ decides permanent blockage for every candidate and every rival subset, even the empty set. For each choice admitting a win, keep one winning word. The largest cost among those words suffices, with zero if there are none.

- [`Graviterra.Scores.natural`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Natural.lean)
- [`Graviterra.Scores.realize`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Natural.lean)
- [`Graviterra.Scores.permanent`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Natural.lean)
- [`Graviterra.Scores.domination`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Natural.lean)
- [`Graviterra.Scores.stabilize`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Natural.lean)

**Fourteen two-probe comparisons (formal supplement).** For all finite integer tables in $[0,U]\times[0,V]$, the least uniform cutoff is the maximum of 1 and all $x+y$ with $1\le x\le V$, $1\le y\le U$ and $\gcd(x,y)=1$. The 1 covers wins using only one probe. The pairs are exactly the possible least-cost wins using both probes. For each such win two distinct rivals suffice to force both counts to be at least $x$ and $y$, respectively.

For integer scores in $[0,H]^2$ with $H\ge2$, the cutoff is $2H-1$. Thus at **every** $N\ge 2H-1$ and for a nonempty rival subset, blockage through $N$ is equivalent to convex domination by those rivals (`finite_domination`). For example, $(1,4)$ beats both $(0,5)$ and $(4,0)$ precisely when $x>y$ and $4y>3x$. These force $y\ge4$, and $(5,4)$ wins. Testing only through cost eight would miss that win.

Conversely, fix $N$ and put $K=\max(N,2N-3)$. The integer candidate $(K,K)$ and rivals in $[0,2K]^2$ realize the comparison rule through $N$ for any family of real two-probe gains. Even for finite families with a freely chosen candidate the least universal cap on all entries is $2K$. The proof of `sharp_palette` uses two opposite gain rows without ties on the tested words to show why the whole range is necessary.

- [`Graviterra.Scores.Binary.primitive`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Axis.lean)
- [`Graviterra.Scores.Binary.certificate`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Axis.lean)
- [`Graviterra.Scores.Binary.mixed_bounds`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Axis.lean)
- [`Graviterra.Scores.Binary.least_counts`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Axis.lean)
- [`Graviterra.Scores.Binary.forced_corners`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Axis.lean)
- [`Graviterra.Scores.Binary.axial_model`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Axis.lean)
- [`Graviterra.Scores.Binary.spectrum`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Axis.lean)
- [`Graviterra.Scores.Binary.stable_iff`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Axis.lean)
- [`Graviterra.Scores.Binary.square`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Axis.lean)
- [`Graviterra.Scores.Binary.coprime_box`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Axis.lean)
- [`Graviterra.Scores.Binary.finite_domination`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Axis.lean)
- [`Graviterra.Scores.Binary.shared_root`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Palette.lean)
- [`Graviterra.Scores.Binary.sharp_palette`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Palette.lean)
- [`Graviterra.Scores.Binary.palette_iff`](https://github.com/graviterra/reconstruction-proofs/blob/b38a29f749d68b5e79d07d9095aeb99fd3d9d257/04-natural/TetraStereo/Palette.lean)

## Smooth four-probe tops in the original count lattice

[04-normalization](https://github.com/graviterra/reconstruction-proofs/tree/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/verification/checker.log)

- [`Graviterra.Normal.pair_floor`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/TetraStereo/Signed.lean)
- [`Graviterra.Normal.positive_contacts`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/TetraStereo/Signed.lean)
- [`Graviterra.Normal.primitive_anchors`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/TetraStereo/Signed.lean)
- [`Graviterra.Normal.normalize`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/TetraStereo/Normalize.lean)
- [`Graviterra.Normal.support_of_edges`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/TetraStereo/Exposed.lean)
- [`Graviterra.Normal.smooth_iff`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/TetraStereo/Orthant.lean)
- [`Graviterra.Normal.smooth_classification`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/TetraStereo/Original.lean)
- [`Graviterra.Normal.all_rows`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-normalization/TetraStereo/Original.lean)

## Four-probe attainment at 29 and all budgets from 38

[04-onset](https://github.com/graviterra/reconstruction-proofs/tree/03968853b825fec266201037565d682025ca0ca7/04-onset) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/verification/checker.log)

- [`Graviterra.Onset.third_table`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/TetraStereo/Onset.lean)
- [`Graviterra.Onset.offset_spectrum`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/TetraStereo/Onset.lean)
- [`Graviterra.Onset.explicit_exit`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/TetraStereo/Onset.lean)
- [`Graviterra.Onset.shifted_floor`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/TetraStereo/Onset.lean)
- [`Graviterra.Onset.upper_four`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/TetraStereo/Onset.lean)
- [`Graviterra.Onset.four_onset`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/TetraStereo/Onset.lean)
- [`Graviterra.Onset.rival_maxima`](https://github.com/graviterra/reconstruction-proofs/blob/03968853b825fec266201037565d682025ca0ca7/04-onset/TetraStereo/Onset.lean)

## Sharp minimum measurement counts in every dimension

[04-optimal](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/verification/checker.log)

- [`Graviterra.Ties.triangle_rank`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/TriangleRank.lean)
- [`Graviterra.Ties.triangle_extra`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/TriangleRank.lean)
- [`Graviterra.Ties.triangular`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Signs.lean)
- [`Graviterra.Ties.binomial_split`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Signs.lean)
- [`Graviterra.Ties.split_count`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Partition.lean)
- [`Graviterra.Ties.fiber_count`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Partition.lean)
- [`Graviterra.Ties.vertex_full`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Anti.lean)
- [`Graviterra.Ties.anti_vertex`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Anti.lean)
- [`Graviterra.Ties.positive_weights`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Anti.lean)
- [`Graviterra.Ties.anti_positive`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Anti.lean)
- [`Graviterra.Ties.sparse_rank_coefficients`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Optimal.lean)
- [`Graviterra.Ties.sparse_coefficients`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Optimal.lean)
- [`Graviterra.Ties.word_bound`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Optimal.lean)
- [`Graviterra.Ties.exact_minima`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal/TetraStereo/Optimal.lean)

## The geometric criterion for parity extremizers

[04-parity](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/verification/checker.log)

For the [two rival counts](#simultaneous-next-wins-normalized-frequencies-and-affine-rank), $J(d,N)\le H(d,N)\le 2^d-2$ when $d\ge 2$. Equality for $H$ has a geometric test. Take $2^d-2$ nonnegative integer contacts of costs $1$ through $N$ and one later count $q$ of cost $T>N$. Together with zero, they must represent every parity class once and have no further lattice points in their convex hull. After dividing each nonzero vector by its cost, each contact must lie outside the convex hull of the others and the normalized $q$.

Requiring $T=N+1$ characterizes equality for $J$. Requiring $T\le R$ instead characterizes the existence of a minimal premise of this size with a strict root win by deadline $R$. The construction may change the scores. For $d\ge4$ the two counts reach the bound for every $N\ge9d+20$.

- [`Graviterra.Criterion.noEarlier`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Reverse.lean)
- [`Graviterra.Criterion.reverse`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Reverse.lean)
- [`Graviterra.Criterion.hull_iff`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Primal.lean)
- [`Graviterra.Criterion.primal_iff`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Primal.lean)
- [`Graviterra.Criterion.forward`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Proof.lean)
- [`Graviterra.Criterion.characterization`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Primal.lean)
- [`Graviterra.Criterion.deadline`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Primal.lean)
- [`Graviterra.Criterion.next_cost`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Primal.lean)
- [`Graviterra.Frontier.premise_iff`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Extremal.lean)
- [`Graviterra.Frontier.strict_exit`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Extremal.lean)
- [`Graviterra.Frontier.upper_limit`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Extremal.lean)
- [`Graviterra.Frontier.H_iff`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Extremal.lean)
- [`Graviterra.Frontier.J_iff`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Extremal.lean)
- [`Graviterra.Frontier.every_rank_one`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Numbers.lean)
- [`Graviterra.Frontier.all_offsets`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Numbers.lean)
- [`Graviterra.Frontier.all_four`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Numbers.lean)
- [`Graviterra.Frontier.three_lower`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Numbers.lean)
- [`Graviterra.Frontier.two`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-parity/TetraStereo/Numbers.lean)

## Planar forcing and determination extrema

[04-planar](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-planar) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-planar/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-planar/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-planar/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-planar/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-planar/verification/checker.log)

Take $k\ge 1$ real profiles on two probes, each winning strictly at some nonnegative integer count pair. Each measurement reports the largest dot product. Over all such families, the least number of measurements forcing every matching finite list to contain all $k$ profiles is $2k+1$. With competitors limited to $k$ profiles, $2k$ measurements suffice to recover the list up to permutation, and this is sharp.

- [`Graviterra.Ties.planar_bound`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-planar/TetraStereo/Planar.lean)
- [`Graviterra.Ties.planar_examples`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-planar/TetraStereo/Planar.lean)
- [`Graviterra.Ties.planar_minima`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-planar/TetraStereo/Planar.lean)

<a name="positive-lengths-for-finite-determining-panels"></a>

## The exact cost of erasures in two-probe reconstruction

**A supplement to §§5–8.** Each measurement records the largest dot product of a finite nonempty family of real profiles with a word of two nonnegative integer counts. A panel is a finite set of words. It forces the profiles if every finite list with the same maxima on the panel contains each original profile. Extra entries are allowed. The ten new comparisons concern erasures of entire readings. All surviving readings are exact.

Suppose each of the $k$ profiles wins strictly at some nonzero word. Let $m$ be the minimum forcing size with no losses. A panel of nonzero words that still forces the family after any $t$ or fewer erasures has minimum size

$$
m+kt,\qquad m\le 3k.
$$

For one profile the minimum is $t+3$. More generally, the attainable sizes are exactly $q+kt$ for attainable ordinary forcing sizes $q$. The ordinary panel may contain the zero word. There is no cap on word length.

**Testing a given panel.** The direction of $(a,b)$ is $b/(a+b)$. A word is tight for a profile when that profile attains the observed maximum, including a tie. For each profile and every pair of directions, count its tight words outside those directions. The panel survives $t$ erasures exactly when every such count exceeds $t$. This test requires nonzero words and correct maxima on the panel. It does not require strict exposure. Different words in the same direction count as separate readings.

The five original comparisons concern positive lengths on arbitrary finite nonempty probe sets. They allow one to replace the zero word while preserving panel size for list determination, forcing, and envelope determination with bounded competitor size.

[04-positive](https://github.com/graviterra/reconstruction-proofs/tree/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/verification/checker.log)

- [`Graviterra.Panel.exact_cost`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Resilience.lean)
- [`Graviterra.Panel.spectrum`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Resilience.lean)
- [`Graviterra.Panel.resilient_iff`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Resilience.lean)
- [`Graviterra.Panel.trim`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Resilience.lean)
- [`Graviterra.Panel.extend_once`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Resilience.lean)
- [`Graviterra.Panel.avoiding_family`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Resilience.lean)
- [`Graviterra.Panel.forces_iff`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Resilience.lean)
- [`Graviterra.Panel.minimum`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Resilience.lean)
- [`Graviterra.Panel.attainable`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Resilience.lean)
- [`Graviterra.Panel.singleton_minimum`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Resilience.lean)
- [`Graviterra.Panel.replace_empty`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Proof.lean)
- [`Graviterra.Panel.transfer`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Proof.lean)
- [`Graviterra.Panel.ordinary_panels`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Proof.lean)
- [`Graviterra.Panel.forcing_panels`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Proof.lean)
- [`Graviterra.Panel.spare_panels`](https://github.com/graviterra/reconstruction-proofs/blob/620a7b1897cf7f159fa45c89a885fb7781241024/04-positive/TetraStereo/Proof.lean)

## Quotient lattice contacts and the strict determinant obstruction

The theorem `rank_four_witness` proves that a single configuration meets every hypothesis of `determinant_bound` and `simple_bound` in ambient dimension four and quotient dimension three. In edge coordinates the top is $x=(3,7,9,11)$. In the new basis $D x=q=e_0$ with $\det D=1$. The matrix $A$ with columns $D(x-e_i)$ has determinant $-29$ and satisfies $A(x/29)=q$.

Each contact $v$ selects a linear form $h_v$ with $h_v(q)=1$. If the selection were linear in $v$, then $v\mapsto h_v(q)$ would be a linear functional taking value one on every contact. Write $a_i=x-e_i$ and take a fifth contact $w=(2,6,7,9)$. The identity

$$
29w=14a_0-6a_1+13a_2+3a_3
$$

still holds after applying $D$. Applying this hypothetical functional would give $29=14-6+13+3=24$. The configuration therefore admits normalized supporting forms, yet no linear map from the ambient space to its dual can supply them at all contacts.

The [hosted preflight](https://github.com/graviterra/reconstruction-proofs/actions/runs/51615261413) passed for all 17 declarations below. The [official artifact](../records/04-quotient-preflight.zip) contains the mechanical report.

[04-quotient](https://github.com/graviterra/reconstruction-proofs/tree/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/verification/checker.log)

- [`Graviterra.FirstWin.parity_descent`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Lift.lean)
- [`Graviterra.FirstWin.cheap`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Lift.lean)
- [`Graviterra.FirstWin.strict_min`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Contacts.lean)
- [`Graviterra.FirstWin.lift_contacts`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Contacts.lean)
- [`Graviterra.FirstWin.quotient_points`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Contacts.lean)
- [`Graviterra.FirstWin.primitive_top`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Width.lean)
- [`Graviterra.FirstWin.width`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Width.lean)
- [`Graviterra.FirstWin.boundary`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Measure.lean)
- [`Graviterra.FirstWin.volume_slab`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Measure.lean)
- [`Graviterra.FirstWin.volume_body`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Measure.lean)
- [`Graviterra.FirstWin.compact_packing`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Measure.lean)
- [`Graviterra.FirstWin.pole_projection`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Faces.lean)
- [`Graviterra.FirstWin.volume_zone`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Faces.lean)
- [`Graviterra.FirstWin.zone_avoids`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Determinant.lean)
- [`Graviterra.FirstWin.determinant_bound`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Determinant.lean)
- [`Graviterra.FirstWin.simple_bound`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/Index.lean)
- [`Graviterra.FirstWin.rank_four_witness`](https://github.com/graviterra/reconstruction-proofs/blob/89f7eba73bda358a18dc6c7e479c5d1e9e17cf16/04-quotient/TetraStereo/RankFour.lean)

## The exact extremum with an affine first-layer constraint

[04-rankprice](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-rankprice) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-rankprice/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-rankprice/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-rankprice/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-rankprice/verification/checker.log)

- [`Graviterra.RankPrice.upper_bound`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-rankprice/TetraStereo/RankPrice.lean)
- [`Graviterra.RankPrice.attained`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-rankprice/TetraStereo/RankPrice.lean)
- [`Graviterra.RankPrice.affine_optimum`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-rankprice/TetraStereo/RankPrice.lean)
- [`Graviterra.RankPrice.six_probe_affine`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-rankprice/TetraStereo/RankPrice.lean)

<a name="constructing-efficient-measurement-panels-in-every-dimension"></a>

## Constructing efficient measurement panels in dimensions at least two

[04-realization](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/verification/checker.log)

Let $d\ge 2$ and $k\ge 1$. Write $t=p_d(k)$ for the [threshold in §7](../COVERAGE.md#4--one-more-copy-how-independent-tests-reveal-hidden-generators). One family of $k$ real profiles, each strictly best on some nonnegative integer word, admits two panels. At most $k+t$ measurements force every matching finite list to contain the profiles. At most $\min(kd,k+t)$ measurements recover the whole list among competitors of size at most $k$. The panels may differ.

The construction is unconditional. The minima theorem in this project assumes that any $v\ge 2$ vertices cut out by $p$ measured halfspaces with real bounds satisfy $v+1\le F_d(p)$. The [separate polynomial proof](#sharp-minimum-measurement-counts-in-every-dimension) establishes that inequality and both minima.

- [`Graviterra.Cyclic.even_count`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/TetraStereo/Roots.lean)
- [`Graviterra.Cyclic.alternating_count`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/TetraStereo/Roots.lean)
- [`Graviterra.Cyclic.patterns`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/TetraStereo/Roots.lean)
- [`Graviterra.Sign.signs`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/TetraStereo/Sign.lean)
- [`Graviterra.Sign.margin`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/TetraStereo/Sign.lean)
- [`Graviterra.Sign.polynomial`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/TetraStereo/Sign.lean)
- [`Graviterra.Ties.moment_realization`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/TetraStereo/Moment.lean)
- [`Graviterra.Ties.signed_selection`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/TetraStereo/Actual.lean)
- [`Graviterra.Ties.vertex_realization`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/TetraStereo/Actual.lean)
- [`Graviterra.Ties.panels_exist`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/TetraStereo/Actual.lean)
- [`Graviterra.Ties.cyclic_minima`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-realization/TetraStereo/Actual.lean)

## Two-parity obstructions at simple four-dimensional tops

[04-residual](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-residual) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residual/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residual/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residual/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residual/verification/checker.log)

- [`Graviterra.Simple.residual_exclusion`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residual/TetraStereo/Residual.lean)
- [`Graviterra.Simple.contacts_exclusion`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residual/TetraStereo/Bridge.lean)

## Small cyclic lattice representatives and budget layers

[04-residues](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-residues) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residues/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residues/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residues/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residues/verification/checker.log)

- [`Graviterra.Residues.cover`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residues/TetraStereo/Classes.lean)
- [`Graviterra.Residues.catalogue`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residues/TetraStereo/Classes.lean)
- [`Graviterra.Residues.all_shifts`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residues/TetraStereo/Classes.lean)
- [`Graviterra.Residues.canonical_layers`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-residues/TetraStereo/Layers.lean)

## Rigidity of the first wins at even budgets

[04-rigidity](https://github.com/graviterra/reconstruction-proofs/tree/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/verification/checker.log)

**The two contact families (§§17–18).** Write a signed point as $(h,z)\in\mathbb Z\times\mathbb Z^k$, with coordinates of $z$ indexed from $0$ to $k-1$. Its cost is $Bh+\sum_i z_i$. Each contact $A_a$ has its own rival $a$. Write $\mathbf 1_S$ for the indicator of a subset and $e_j$ for a unit vector.

| Point | Signed coordinates | Indices |
|---|---|---|
| Cube contact | $(1,\mathbf 1_S)$ | Every subset $S$, including the empty set |
| Second contact | $(2,2e_{\min S}-\mathbf 1_S)$ | Every subset $S$ with at least two elements |
| Prescribed win $W_j$ | $(2,e_j)$ | Each index $j$ |

In the second family the least index in $S$ has entry $+1$, the remaining indices in $S$ have entry $-1$ and all other entries are zero. A subset appearing in both families gives two different rivals.

**Which signs force the answer?** For integers $B\ge k\ge1$, put $s_0=B-k$ and $s_i=1$ for $i>0$. The physical counts $P_B(h,z)=(h,z+hs)$ sum to the signed cost. For each rival $a$, take a real additive gain $g_a$ on the integer count lattice, equal to the candidate’s score minus that rival’s. Each gain must satisfy all three inequalities below.

$$
g_a(P_B(A_a))\le 0,\qquad
g_a(P_B(A_b))>0\quad(b\ne a),\qquad
g_a(P_B(W_j))>0\quad(\text{every }j).
$$

The middle condition ranges over every other contact in **both** families. A win requires all gains to be strictly positive. Among nonnegative integer counts of total at most $2B+1$, `physical_rigid` says a word wins exactly when it equals some $P_B(W_j)$. All these words cost $2B+1$. The theorem makes no claim at higher costs.

The signed version `rigid` allows $k\ge0$, with $B>0$ and $B\ge k$. Impose the same signs directly at $A_a$, $A_b$ and $W_j$ for additive real gains on the signed lattice. For $h\ge0$ and $Bh+\sum_i z_i\le2B+1$, a point wins if and only if it equals some $W_j$. The coordinates of $z$ may be negative.

**Realizing the signs.** For every $k\ge0$, `expose` and `strict_rows` construct integer additive gains. At its own contact each gain is zero in the first construction and strictly negative in the second. Both give strict positivity at every other contact and every prescribed win. The number of rivals is $2^{k+1}-(k+1)$ (`count`). The $k$ vectors $P_B(W_j)$ are linearly independent over the reals for every integer $B$ (`rank`).

For $B\ge k\ge1$, `sharp` gives a single table of nonnegative integer scores with exactly these wins through $2B+1$. Each rival strictly beats the candidate at its own contact of cost between 1 and $2B$, where the candidate strictly beats every other rival. Deleting that rival therefore opens an earlier win.

- [`Graviterra.Rigidity.rigid`](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/TetraStereo/Rigidity.lean)
- [`Graviterra.Rigidity.expose`](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/TetraStereo/Expose.lean)
- [`Graviterra.Rigidity.strict_rows`](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/TetraStereo/Expose.lean)
- [`Graviterra.Rigidity.count`](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/TetraStereo/Physical.lean)
- [`Graviterra.Rigidity.rank`](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/TetraStereo/Physical.lean)
- [`Graviterra.Rigidity.physical_rigid`](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/TetraStereo/Physical.lean)
- [`Graviterra.Rigidity.sharp`](https://github.com/graviterra/reconstruction-proofs/blob/0a31b897e42214b401f16b8c2016bc6dfe491e4f/04-rigidity/TetraStereo/Physical.lean)

## The exact four-probe maximum at seven copies

[04-seven](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-seven) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-seven/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-seven/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-seven/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-seven/verification/checker.log)

- [`Graviterra.Four.at_seven`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-seven/TetraStereo/Seven.lean)

## Two six-profile lists attain the factor of two

[04-sharpbudget](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-sharpbudget) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-sharpbudget/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-sharpbudget/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-sharpbudget/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-sharpbudget/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-sharpbudget/verification/checker.log)

For every integer $n\ge12$, budget $n$ is the first at which each [six-profile list](#independent-composition-decoding-panels-and-first-wins) meets both conditions. Each profile wins strictly somewhere and its maximizing words span all four dimensions. Ties contribute to the span. Against all lists of at most six real profiles, the least budget determining either list is exactly $2n$.

- [`Graviterra.Double.maxima`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-sharpbudget/TetraStereo/Six.lean)
- [`Graviterra.Double.six_ready`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-sharpbudget/TetraStereo/Ratio.lean)
- [`Graviterra.Double.agreement`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-sharpbudget/TetraStereo/Ratio.lean)
- [`Graviterra.Double.disagreement`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-sharpbudget/TetraStereo/Ratio.lean)
- [`Graviterra.Double.exact_ratio`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-sharpbudget/TetraStereo/Ratio.lean)

## Anchor cell reduction for simple four-dimensional tops, part 1 of 12

[04-sieve00](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve00) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve00/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve00/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve00/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve00/verification/checker.log)

- [`Graviterra.Sieve.sieve00`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve00/TetraStereo/All0.lean)

## Anchor cell reduction for simple four-dimensional tops, part 2 of 12

[04-sieve01](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve01) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve01/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve01/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve01/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve01/verification/checker.log)

- [`Graviterra.Sieve.sieve01`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve01/TetraStereo/All1.lean)

## Anchor cell reduction for simple four-dimensional tops, part 3 of 12

[04-sieve02](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve02) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve02/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve02/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve02/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve02/verification/checker.log)

- [`Graviterra.Sieve.sieve02`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve02/TetraStereo/All2.lean)

## Anchor cell reduction for simple four-dimensional tops, part 4 of 12

[04-sieve03](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve03) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve03/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve03/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve03/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve03/verification/checker.log)

- [`Graviterra.Sieve.sieve03`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve03/TetraStereo/All3.lean)

## Anchor cell reduction for simple four-dimensional tops, part 5 of 12

[04-sieve04](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve04) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve04/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve04/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve04/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve04/verification/checker.log)

- [`Graviterra.Sieve.sieve04`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve04/TetraStereo/All4.lean)

## Anchor cell reduction for simple four-dimensional tops, part 6 of 12

[04-sieve05](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve05) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve05/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve05/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve05/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve05/verification/checker.log)

- [`Graviterra.Sieve.sieve05`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve05/TetraStereo/All5.lean)

## Anchor cell reduction for simple four-dimensional tops, part 7 of 12

[04-sieve06](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve06) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve06/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve06/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve06/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve06/verification/checker.log)

- [`Graviterra.Sieve.sieve06`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve06/TetraStereo/All6.lean)

## Anchor cell reduction for simple four-dimensional tops, part 8 of 12

[04-sieve07](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve07) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve07/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve07/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve07/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve07/verification/checker.log)

- [`Graviterra.Sieve.sieve07`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve07/TetraStereo/All7.lean)

## Anchor cell reduction for simple four-dimensional tops, part 9 of 12

[04-sieve08](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve08) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve08/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve08/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve08/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve08/verification/checker.log)

- [`Graviterra.Sieve.sieve08`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve08/TetraStereo/All8.lean)

## Anchor cell reduction for simple four-dimensional tops, part 10 of 12

[04-sieve09](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve09) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve09/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve09/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve09/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve09/verification/checker.log)

- [`Graviterra.Sieve.sieve09`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve09/TetraStereo/All9.lean)

## Anchor cell reduction for simple four-dimensional tops, part 11 of 12

[04-sieve10](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve10) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve10/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve10/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve10/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve10/verification/checker.log)

- [`Graviterra.Sieve.sieve10`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve10/TetraStereo/All10.lean)

## Anchor cell reduction for simple four-dimensional tops, part 12 of 12

[04-sieve11](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve11) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve11/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve11/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve11/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve11/verification/checker.log)

- [`Graviterra.Sieve.sieve11`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve11/TetraStereo/All11.lean)

## The exact four-probe maximum at six copies

[04-six](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-six) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-six/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-six/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-six/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-six/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-six/verification/checker.log)

At budget six on four probes, $J(4,6)=H(4,6)=12$. Twelve rivals can block the root through cost six while each has a private strict win and the root wins strictly at cost seven. Even a minimal premise allowing private ties has at most twelve rivals.

- [`Graviterra.Four.at_six`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-six/TetraStereo/Six.lean)

## Spare capacity for lists no larger than the dimension

[04-small](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-small) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-small/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-small/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-small/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-small/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-small/verification/checker.log)

For $1\le k\le d$, $d\ge2$ and a competitor limit $m>k$, suppose each real profile wins strictly on a word positive in every coordinate. Among such families, the smallest panel determining all future maxima has $k+d$ words for $k=1$ and $k+d+1$ for $k\ge2$. The proof uses coordinate examples and requires no cyclic vertex bound.

- [`Graviterra.Facets.basic_cost`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-small/TetraStereo/Minimum.lean)
- [`Graviterra.Facets.sharp_example`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-small/TetraStereo/Minimum.lean)
- [`Graviterra.Facets.spare_minima`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-small/TetraStereo/Minimum.lean)

## Small-index superlattices of the empty four-dimensional simplex

[04-small-index](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-small-index) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-small-index/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-small-index/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-small-index/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-small-index/verification/checker.log)

- [`Graviterra.SmallIndex.quotient_card`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-small-index/TetraStereo/Cyclic.lean)
- [`Graviterra.SmallIndex.no_two_exponent`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-small-index/TetraStereo/Cyclic.lean)
- [`Graviterra.SmallIndex.cyclic`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-small-index/TetraStereo/Cyclic.lean)
- [`Graviterra.SmallIndex.generator`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-small-index/TetraStereo/Cyclic.lean)
- [`Graviterra.SmallIndex.rows`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-small-index/TetraStereo/Cyclic.lean)

## A sharp four-probe threshold and classification for smooth tops

[04-smooth](https://github.com/graviterra/reconstruction-proofs/tree/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/verification/checker.log)

- [`Graviterra.Models.parity_slots`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothFrame.lean)
- [`Graviterra.Models.cover`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothFrame.lean)
- [`Graviterra.Models.costs`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothFrame.lean)
- [`Graviterra.Models.empty_hull`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothHull.lean)
- [`Graviterra.Models.primitive`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothScores.lean)
- [`Graviterra.Models.exposure`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothScores.lean)
- [`Graviterra.Models.minimum`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothScores.lean)
- [`Graviterra.Models.realize`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothScores.lean)
- [`Graviterra.Models.orthant`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothCone.lean)
- [`Graviterra.Models.rays`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothCone.lean)
- [`Graviterra.Models.at_top`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothCone.lean)
- [`Graviterra.Models.basis_expansion`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothCone.lean)
- [`Graviterra.Models.rigidity`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothRigid.lean)
- [`Graviterra.Models.inequivalent`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothRigid.lean)
- [`Graviterra.Models.geometric`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/SmoothGeom.lean)
- [`Graviterra.Smooth.lower`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/Result.lean)
- [`Graviterra.Smooth.identify`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/Result.lean)
- [`Graviterra.Smooth.frame`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/Result.lean)
- [`Graviterra.Smooth.sharp`](https://github.com/graviterra/reconstruction-proofs/blob/015aaebdc57478b79c8e5fda6f5f7f562225ec31/04-smooth/TetraStereo/Result.lean)

## Three independent wins and strict integer priorities at every prefix

[04-strict](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-strict) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-strict/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-strict/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-strict/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-strict/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-strict/verification/checker.log)

For nonnegative integer scores, refinement separates all labels on nonempty words through a chosen budget and preserves strict comparisons there. For a real minimal premise with a strict root win at $N+1$, a different construction produces nonnegative integer scores with strict private wins, a strict blocker on every affordable word and all original strict root wins at $N+1$. The blocker may change. Separation holds through $N+1$ and closure is the identity from $N+1$ onward.

- [`Graviterra.Scores.refine_order`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-strict/TetraStereo/Proof.lean)
- [`Graviterra.Scores.strict_anti`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-strict/TetraStereo/Proof.lean)
- [`Graviterra.Scores.all_prefixes`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-strict/TetraStereo/Proof.lean)
- [`Graviterra.Tables.three_marks`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-strict/TetraStereo/Proof.lean)

## Integer certificates for first-winning words

[04-tables](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/verification/checker.log)

The 19 integer tables cover four probes at budgets 1 through 11 and 29, plus seven examples on six probes. For the four-probe examples the last two counts must vanish. In each table the proof checks a private strict win for each rival. The marked words are exactly the strict root wins through cost $N+1$, all at that cost. On every other permitted word in this range some rival strictly beats the root.

- [`Graviterra.Tables.fourteen_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.thirteen_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.fiftyEight_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.fiftyNine_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.sixtyTwo_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.rankFour_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.fiftyThree_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.earlier_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.fortyThree_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.budget1_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.budget2_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.budget3_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.budget4_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.budget5_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.budget6_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.budget8_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.budget9_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.budget10_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)
- [`Graviterra.Tables.budget11_verified`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-tables/TetraStereo/Examples.lean)

## A direct lattice proof for three probes

[04-three](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/verification/checker.log)

For every positive budget $N$, $J(3,N)=H(3,N)=\min(N+2,5)$. The upper bound $H(3,N)\le5$ holds also at zero. This proof excludes a six-contact parity configuration directly, without assuming the lattice-width result used in the [alternative argument](#the-three-probe-obstruction-in-two-lattice-planes).

- [`Graviterra.Circuit.covariance`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/TetraStereo/Covariance.lean)
- [`Graviterra.Frontier.contact_empty`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/TetraStereo/EmptyContacts.lean)
- [`Graviterra.Frontier.sector_circuit`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/TetraStereo/Circuit.lean)
- [`Graviterra.Frontier.six_placed`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/TetraStereo/Arrange.lean)
- [`Graviterra.Frontier.sectors`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/TetraStereo/Sectors.lean)
- [`Graviterra.Frontier.contact_law`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/TetraStereo/Three.lean)
- [`Graviterra.Frontier.no_six`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/TetraStereo/Three.lean)
- [`Graviterra.Frontier.direct_bound`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/TetraStereo/Three.lean)
- [`Graviterra.Frontier.three_exact`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/TetraStereo/Three.lean)
- [`Graviterra.Frontier.three_constant`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-three/TetraStereo/Three.lean)

## Exact savings from ties in measurements of finite profile lists

[04-ties](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-ties) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-ties/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-ties/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-ties/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-ties/verification/checker.log)

- [`Graviterra.Ties.measurement_counts`](https://github.com/graviterra/reconstruction-proofs/blob/654c1c689c39da5369dfa3bb295b27db235e8499/04-ties/TetraStereo/TieResults.lean)

## Stabilization by changes of integral cost

[04-transport](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-transport) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-transport/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-transport/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-transport/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-transport/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-transport/verification/checker.log)

Fix $d\ge3$. For all sufficiently large $N$, both $H(d,N)$ and $J(d,N)$ equal the maximum of $H(d,M)$ over positive budgets $M$. The proof uses an integral change of coordinates to move one primitive winning word to a prescribed large cost. The [three-probe proof](#a-direct-lattice-proof-for-three-probes) and the [parity criterion](#the-geometric-criterion-for-parity-extremizers) give the eventual values.

- [`Graviterra.Cost.first`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-transport/TetraStereo/First.lean)
- [`Graviterra.Cost.transport`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-transport/TetraStereo/Transport.lean)
- [`Graviterra.Cost.stabilization`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-transport/TetraStereo/Stability.lean)
- [`Graviterra.Cost.realize`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-transport/TetraStereo/Cost.lean)
- [`Graviterra.Cost.move`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-transport/TetraStereo/Move.lean)

## The vertex formulation for optimal measurements

[04-vertices](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/verification/checker.log)

Fix $k\ge1$ profiles in dimension $d\ge2$, each winning strictly on some nonnegative integer word. Let $v(S)$ be the fewest measurements that make every profile in $S$ a vertex of the intersection of the measured halfspaces. Forcing all profiles against arbitrary finite lists costs $k+v(\text{all})$. Recovery among lists of size at most $k$ costs the minimum of $v(S)+|S|+(k-|S|)d$ over subsets $S$.

The minima over families for $k\le d$ are unconditional here. For $k>d$ the reduction assumes a bound on vertex counts and a matching realization. See the [construction](#constructing-efficient-measurement-panels-in-dimensions-at-least-two) and the [proof of the vertex bound](#sharp-minimum-measurement-counts-in-every-dimension).

- [`Graviterra.Ties.rank_iff`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/TetraStereo/Vertices.lean)
- [`Graviterra.Ties.forcing_vertices`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/TetraStereo/Vertices.lean)
- [`Graviterra.Ties.recovery_vertices`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/TetraStereo/Vertices.lean)
- [`Graviterra.Ties.envelope_bounds`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/TetraStereo/Vertices.lean)
- [`Graviterra.Ties.tighten`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/TetraStereo/Vertices.lean)
- [`Graviterra.Ties.envelope_reduction`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/TetraStereo/Vertices.lean)
- [`Graviterra.Ties.base_bound`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/TetraStereo/Vertices.lean)
- [`Graviterra.Ties.base_examples`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/TetraStereo/Vertices.lean)
- [`Graviterra.Ties.small_minima`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/TetraStereo/Vertices.lean)
- [`Graviterra.Ties.cyclic_reduction`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-vertices/TetraStereo/Vertices.lean)

## The three-probe obstruction in two lattice planes

[04-width](https://github.com/graviterra/reconstruction-proofs/tree/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-width) · [Guide](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-width/README.md) · [Statements](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-width/Challenge.lean) · [Provenance](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-width/formalization.yaml) · [Comparator](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-width/verification/report.json) · [Kernel replay](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-width/verification/checker.log)

Every point of a [parity configuration](#the-geometric-criterion-for-parity-extremizers) is exposed. In dimension three, a configuration with six contacts cannot lie on two consecutive lattice planes. Those two conclusions are unconditional. Deducing $H(3,N)\le5$ by this route assumes the width theorem for exposed finite sets in the nonnegative integer lattice containing zero and no further lattice points in their hull. The [direct proof](#a-direct-lattice-proof-for-three-probes) avoids this hypothesis.

- [`Graviterra.Frontier.no_width`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-width/TetraStereo/Width.lean)
- [`Graviterra.Frontier.vertices`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-width/TetraStereo/Width.lean)
- [`Graviterra.Frontier.three_upper`](https://github.com/graviterra/reconstruction-proofs/blob/cec4e87497e91de4b9fe760a2c8f3594cc303e47/04-width/TetraStereo/Width.lean)
