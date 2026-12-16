import TetraStereo.Combinatorics.UniversalPriceAccuracy
import TetraStereo.Combinatorics.UniversalPriceCatalan
import TetraStereo.Combinatorics.UniversalPriceCompact
import TetraStereo.Combinatorics.UniversalPriceCompare
import TetraStereo.Combinatorics.UniversalPriceCritical
import TetraStereo.Combinatorics.UniversalPriceDelay
import TetraStereo.Combinatorics.UniversalPriceEngine
import TetraStereo.Combinatorics.UniversalPriceFast
import TetraStereo.Combinatorics.UniversalPriceHingeUniform
import TetraStereo.Combinatorics.UniversalPriceNeighborhood
import TetraStereo.Combinatorics.UniversalPricePreference
import TetraStereo.Combinatorics.UniversalPriceGuards
import TetraStereo.Combinatorics.UniversalPriceRaw

/-! # Energy, common endpoints and synchronized motions on finite spatial graphs -/
namespace TetraStereo.Combinatorics.Universal.Price
open Filter
open scoped Topology
open Ray
variable {J : Type}

variable {I : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
    (xs : List I) (u : J → ℚ) (full : ∀ i, i ∈ xs)
    (D : Formula (J ⊕ I)) (p : Potential (J ⊕ I))
    {v : ℝ → ℝ} (h : Front (sublevel xs D p) (real u) v)
include full h

theorem computed_test :
    UniformTest xs D p u v ((accuracyM xs D p u).out : ℝ) :=
  accuracyM_spec xs u full D p h

/-- A bounded sequence at the computed power suffices for one continuous
motion to every order with a finite limiting configuration. -/
theorem sequence_criterion :
    (∃ q, LimitAt D p u v q) ↔
      ∃ (t : ℕ → ℝ) (x : ℕ → I → ℝ) (R : ℝ), Tendsto t atTop (𝓝[>] (0:ℝ)) ∧
        ∀ n, 0 < t n ∧ ‖x n‖ ≤ R ∧
          x n ∈ approxSet D p u v (t n) ((t n)^((accuracyM xs D p u).out:ℝ)) :=
  bounded_sequence_iff xs u full D p h (computed_test xs u full D p h)

/-- Uniform with respect to the choice of a positive tolerance below the
computed power. The same compact bound is required at the largest tolerance. -/
theorem compact_criterion {K : Set (I → ℝ)} {a : ℝ → ℝ} (hK : IsCompact K)
    (bound : ∀ᶠ t in 𝓝[>] (0:ℝ), approxSet D p u v t (t^((accuracyM xs D p u).out:ℝ)) ⊆ K)
    (tol : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < a t ∧ a t ≤ t^((accuracyM xs D p u).out:ℝ)) :
    IsCompact (limitSet D p u v) ∧ (limitSet D p u v).Nonempty ∧
    Tendsto (fun t => Metric.hausdorffDist (approxSet D p u v t (a t)) (limitSet D p u v))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have k := computed_test xs u full D p h
  obtain ⟨c,n⟩ := limitSet_compact xs u full D p h k hK bound
  exact ⟨c,n,hausdorff_tendsto xs u full D p h k hK bound tol⟩

assert_kernel_only computed_test
assert_kernel_only sequence_criterion
assert_kernel_only compact_criterion
assert_kernel_only existence
assert_kernel_only scanM_spec
assert_kernel_only Law.unique
assert_kernel_only Law.squeeze
assert_kernel_only compareM_spec
assert_kernel_only Separates.order
assert_kernel_only expandM_spec
assert_kernel_only expandM_take
assert_kernel_only Expansion.ordered
assert_kernel_only runM_spec
assert_kernel_only runM_motion
assert_kernel_only exact_criterion
assert_kernel_only Presented.rigid
assert_kernel_only guard_iff
assert_kernel_only guard_test
assert_kernel_only accuracyCost_spec
assert_kernel_only accuracy_iff
assert_kernel_only limitSet_closed
assert_kernel_only empty_iff_escape
assert_kernel_only local_hausdorff
assert_kernel_only posesM_spec
assert_kernel_only Common.meetM_spec
assert_kernel_only Common.pair_iff
assert_kernel_only Sync.solveM_spec
assert_kernel_only Sync.solve_iff
assert_kernel_only Sync.solve_power
assert_kernel_only Sync.conflict_bound
assert_kernel_only Sync.small_conflict
assert_kernel_only Sync.helly
assert_kernel_only Sync.solve_helly
assert_kernel_only Sync.raw_helly
assert_kernel_only Sync.RawRing.critical
assert_kernel_only Sync.RawRing.not_excess_one
assert_kernel_only Guards.critical
assert_kernel_only Guards.empty_span
assert_kernel_only Guards.no_common_domain
assert_kernel_only Fork.split_decisions
assert_kernel_only Fork.joint_min
assert_kernel_only Fork.no_shared
assert_kernel_only Realize.identical
assert_kernel_only Realize.shared_exact
assert_kernel_only Realize.both_decisions
assert_kernel_only Realize.fastM_spec
assert_kernel_only Realize.fast_both
assert_kernel_only Realize.spatial_replay
assert_kernel_only perturbed_margin_iff
assert_kernel_only marginQ_cast
assert_kernel_only facet_witnesses
assert_kernel_only minimum_degree
assert_kernel_only minimum_allowing_zero
assert_kernel_only Helly.unbounded
assert_kernel_only Helly.degree_failure
assert_kernel_only Helly.sharp_degree
assert_kernel_only Helly.critical
assert_kernel_only Helly.moving_rank
assert_kernel_only Delay.sharp_all
assert_kernel_only Delay.no_uniform
assert_kernel_only Preference.infinite_family
assert_kernel_only OpenRing.separation
assert_kernel_only OpenRing.same_price_disjoint
assert_kernel_only OpenRing.not_presented
assert_kernel_only Hinge.power_law
assert_kernel_only Hinge.Series.compiled
assert_kernel_only Hinge.Series.remainder_sharp
assert_kernel_only Hinge.Series.trunc_uniform
assert_kernel_only Hinge.Series.twenty_iff
end TetraStereo.Combinatorics.Universal.Price
