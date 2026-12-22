import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptote

/-!
# Unconfined forces with asymptotically linear growth
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ} 
variable {A T : X →L[ℝ] X} {h s b K σ : ℝ} {p d : X}


theorem linear_growth [FiniteDimensional ℝ X] (hf : ContDiff ℝ 1 F) (hk : 0 ≤ K)
    (hg : ∀ x, ‖F x‖ ≤ K * ‖x‖ + b) : Complete F := by
  let k : ℝ≥0 := ⟨max 1 (K+b), zero_le_one.trans (le_max_left _ _)⟩
  have hb : 0 ≤ b := by simpa using (norm_nonneg _).trans (hg 0)
  have hs : ContDiff ℝ 1 (Flight.field F) := contDiff_snd.prodMk (hf.comp contDiff_fst)
  have hm (z : X × X) : ‖Flight.field F z‖ ≤ k * max ‖z‖ 1 := by
    let r := max ‖z‖ 1
    have hr : 1 ≤ r := le_max_right _ _
    have hn : 0 ≤ r := zero_le_one.trans hr
    have hx : ‖z.1‖ ≤ r := (norm_fst_le z).trans (le_max_left _ _)
    have hv : ‖z.2‖ ≤ r := (norm_snd_le z).trans (le_max_left _ _)
    change max ‖z.2‖ ‖F z.1‖ ≤ k * r
    apply max_le
    · exact hv.trans (le_mul_of_one_le_left hn (le_max_left _ _))
    · refine (hg _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
        (show K+b ≤ (k:ℝ) from le_max_right _ _) hn))
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hx hk) (le_mul_of_one_le_right hb hr)
  intro x v
  obtain ⟨w,wi,dw⟩ := linear_flow hs.locallyLipschitz hm (x,v)
  exact ⟨fun t => (w t).1,fun t => (w t).2,congrArg Prod.fst wi,congrArg Prod.snd wi,
    fun t => (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (dw t),
    fun t => (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (dw t)⟩

/-- At infinity the nonlinear correction is bounded. -/
structure Offset (F : X → X) (A : X →L[ℝ] X) (b : ℝ) : Prop where
  paired : ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ
  bound : ∀ x, ‖F x - A x‖ ≤ b

theorem Offset.complete [FiniteDimensional ℝ X] (o : Offset F A b) (hf : ContDiff ℝ 1 F) :
    Complete F :=
  linear_growth hf (norm_nonneg A) fun x => (norm_le_norm_sub_add _ (A x)).trans
    ((add_le_add (o.bound _) (A.le_opNorm _)).trans_eq (add_comm _ _))

assert_kernel_only linear_growth
assert_kernel_only Offset.complete

end TetraStereo.Engine.RingSaddle.Passage
end
