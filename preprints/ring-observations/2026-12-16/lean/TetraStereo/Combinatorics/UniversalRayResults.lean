import TetraStereo.Combinatorics.UniversalRayTransfer
import TetraStereo.Combinatorics.UniversalRayUnscaled

/-! # Classification and realization of joint measurement rates on moving rings -/
namespace TetraStereo.Combinatorics.Universal.Ray
open Filter
open scoped Topology

/-!
All rates concern one common spatial placement at each t. The transfer
preserves the attainable rates. It need not preserve the source graph,
individual configurations, factors or energetics. The reference chain
is determined by the number of measurements. Its two extra polynomial
readings depend on the source problem.
-/

variable {I : Type} {n : ℕ} [DecidableEq I] [Fintype I]

/-- One synthesized list handles every real query. The last conjunct
uses the explicit embedded motion for each strictly positive lift. -/
theorem classification (s : Molecule I (Fin n)) (js : List (Fin n))
    (full : ∀ i, i ∈ s.atoms) (cover : ∀ j, j ∈ js) :
    let cs := (s.allRatesM js).out
    (s.allRatesM js).steps = s.allRatesCost js ∧
    (∀ w : Fin n → ℝ,
      (s.Approx w ↔ s.Path w) ∧
      (s.Path w ↔ ∃ a ∈ cs, Cone a w) ∧
      (s.Path w ↔ Chain.Reads cs w) ∧
      (s.Path w ↔ ∃ u : Fin (n+1) → ℝ, relative u = w ∧
        (Chain.single (liftWalls cs)).Branch 1 u (Chain.layout 0))) ∧
    (∀ u : Fin (n+1) → ℝ, (∀ i, 0 < u i) →
      (s.Path (relative u) ↔ Chain.Canonical cs u)) := by
  have h := s.allRatesM_spec js full cover
  exact ⟨h.2,fun w => ⟨s.approx_iff js full cover w,(h.1 w).symm,s.two_readings js full cover w,
    s.one_inequality js full cover w⟩,s.embedded_motion js full cover⟩

/-- An exact finite test with no quantification over real coordinates
in the executable. The lifted integers are supplied as inputs. -/
theorem snapshot (s : Molecule I (Fin n)) (js : List (Fin n))
    (full : ∀ i, i ∈ s.atoms) (cover : ∀ j, j ∈ js)
    (u : Fin (n+1) → ℕ) (p : ∀ i, 0 < u i) :
    let cs := (s.allRatesM js).out
    let w := relative (fun j => (u j:ℝ))
    let model := Chain.single (liftWalls cs)
    (s.transferM js u).steps = s.transferCost js u ∧
    (s.Path w ↔ (s.transferM js u).out = true) ∧
    (s.Path w ↔ model.Legal (Chain.shot (liftWalls cs) u)) ∧
    (s.Path w ↔ model.Anchored (fun j => (u j:ℝ)) (Chain.layout 0)) := by
  have h := s.transferM_spec js full cover u
  have e := h.1.symm.trans (Chain.finite_iff (s.allRatesM js).out u p)
  exact ⟨h.2,h.1.symm,e,e.trans (Chain.shot_iff _ _ p)⟩

assert_kernel_only classification
assert_kernel_only snapshot
assert_kernel_only Molecule.finite_profile
assert_kernel_only Molecule.common_denominator
assert_kernel_only Molecule.runM_path
assert_kernel_only Molecule.startsM_spec
assert_kernel_only Molecule.runAnchorM_spec
assert_kernel_only Molecule.anchor_rates
assert_kernel_only atlasM_spec
assert_kernel_only anchor_iff
assert_kernel_only log_iff
assert_kernel_only rational_closure
assert_kernel_only closed_rates
assert_kernel_only cone_closed
assert_kernel_only cone_smul
assert_kernel_only cone_add
assert_kernel_only integer_sample_tight
assert_kernel_only sampler_lower
assert_kernel_only strictChain_radius
assert_kernel_only Chain.connected
assert_kernel_only Chain.embedded
assert_kernel_only Chain.image_iff
assert_kernel_only Chain.unchanged
assert_kernel_only Chain.programmed
assert_kernel_only Chain.reads_iff
assert_kernel_only Chain.canonical_iff
assert_kernel_only Chain.single_iff
assert_kernel_only Chain.shot_spec
assert_kernel_only Ring.path_iff
assert_kernel_only Ring.zero_minimum
assert_kernel_only Ring.fixed_counterexample
assert_kernel_only Ring.flat_branch_iff
assert_kernel_only Ring.guarded_iff
assert_kernel_only Ring.Fast.steps
assert_kernel_only Ring.Fast.rate_examples
assert_kernel_only Ring.Fast.factor_examples
assert_kernel_only Ring.Fast.branch_examples
assert_kernel_only Example.fork_scale
assert_kernel_only Example.fork_checks
assert_kernel_only Example.raw_pass_iff
assert_kernel_only Example.unscaled_interval
assert_kernel_only Example.unscaled_finite
assert_kernel_only Example.rescale_check
end TetraStereo.Combinatorics.Universal.Ray
