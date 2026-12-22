import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefAnalyticNetwork
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The first two derivatives of a position observation

Reverse time lifts each target position variation to a launch variation.
For an odd acceleration, phase inversion commutes with the flow and the
position Hessian vanishes at the zero launch.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set

theorem second_zero_of_odd {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : U → V) (ho : ∀ x, Q (-x) = -Q x) :
    fderiv ℝ (fderiv ℝ Q) 0 = 0 := by
  have he (x : U) : fderiv ℝ Q (-x) = fderiv ℝ Q x := by
    have h := fderiv_comp_smul (f := Q) (x := x) (-1 : ℝ)
    simp only [neg_one_smul, ho, fderiv_fun_neg, neg_inj] at h
    exact h.symm
  have h := fderiv_comp_smul (f := fderiv ℝ Q) (x := 0) (-1 : ℝ)
  simp only [neg_one_smul, he, neg_zero] at h
  haveI : IsAddTorsionFree (U →L[ℝ] U →L[ℝ] V) := .of_isTorsionFree ℝ _
  exact neg_eq_self.mp h.symm

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {F : X → X}

theorem Complete.atTime_odd (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (ho : ∀ x, F (-x) = -F x) (t : ℝ) (z : X × X) :
    hc.atTime t (-z) = -hc.atTime t z := by
  have m : Motion F (fun s => -(hc.flow z s).1) (fun s => -(hc.flow z s).2) := by
    refine ⟨fun s => ((hc.run z).position s).neg, fun s => ?_⟩
    rw [ho]
    exact ((hc.run z).velocity s).neg
  simpa only [Complete.atTime, hc.start] using hc.actual hf m t

theorem position_second_zero (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ)
    (ho : ∀ x, F (-x) = -F x) (t : ℝ) :
    fderiv ℝ (fderiv ℝ (fun z : X × X => (hc.atTime t z).1)) 0 = 0 := by
  apply second_zero_of_odd
  intro z
  rw [hc.atTime_odd ha.contDiff ho]
  rfl

variable [FiniteDimensional ℝ X]

theorem position_surjective_at (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ)
    (t : ℝ) (z : X × X) :
    Function.Surjective (fderiv ℝ (fun w : X × X => (hc.atTime t w).1) z) := by
  let w := hc.atTime t z
  have d (s : ℝ) (p : X × X) : DifferentiableAt ℝ (hc.atTime s) p :=
    (hc.analytic_atTime ha s p (mem_univ _)).differentiableAt
  have rev : hc.atTime t ∘ hc.atTime (-t) = id := funext (hc.at_reverse ha.contDiff t)
  have hz : hc.atTime (-t) w = z := by
    unfold w
    rw [← hc.at_add ha.contDiff, add_neg_cancel, hc.at_zero]
    rfl
  have h := fderiv_comp w (g := hc.atTime t) (f := hc.atTime (-t)) (d t _) (d (-t) w)
  rw [rev, fderiv_id, hz] at h
  intro x
  refine ⟨fderiv ℝ (hc.atTime (-t)) w (x, 0), ?_⟩
  rw [(d t z).hasFDerivAt.fst.fderiv]
  exact congrArg Prod.fst (DFunLike.congr_fun h.symm (x, 0))

theorem position_surjective (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ) (t : ℝ) :
    Function.Surjective (fderiv ℝ (fun z : X × X => (hc.atTime t z).1) 0) :=
  position_surjective_at hc ha t 0

assert_kernel_only second_zero_of_odd
assert_kernel_only Complete.atTime_odd
assert_kernel_only position_second_zero
assert_kernel_only position_surjective_at
assert_kernel_only position_surjective

end TetraStereo.Engine.RingSaddle.Passage
end
