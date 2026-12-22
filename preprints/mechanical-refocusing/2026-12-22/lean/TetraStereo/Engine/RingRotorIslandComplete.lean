import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorIslandIntegral

/-!
# Complete Newton dynamics from a confining potential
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
variable {D J : Set X} {B C E : ℝ} [FiniteDimensional ℝ X]

/-- Coercivity and local regularity imply completeness. We need no
uniform global regularity of the force and no Hessian bound. -/
theorem Confining.complete (hb : Confining U) (hu : Work F U) (hf : ContDiff ℝ 1 F) :
    Complete F := by
  intro x v
  let J (z : X × X) := kinetic z.2 + U z.1
  have hs : ContDiff ℝ 1 (Flight.field F) := contDiff_snd.prodMk (hf.comp contDiff_fst)
  have hJ : ∀ z, ∃ D : X × X →L[ℝ] ℝ, HasFDerivAt J D z ∧ D (Flight.field F z) = 0 := by
    rintro ⟨a,b⟩
    have df := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt (x := (a,b))
    have ds := (ContinuousLinearMap.snd ℝ X X).hasFDerivAt (x := (a,b))
    simp only [J,kinetic,div_eq_mul_inv]
    refine ⟨_, (ds.norm_sq.mul_const 2⁻¹).add ((hu a).comp (a,b) df),?_⟩
    simp [Flight.field,real_inner_comm b]
  obtain ⟨R,hr⟩ := hb.box hu.diff.continuous (J (x,v)+1)
  have hm : ∀ z, J z = J (x,v) → ‖z‖ ≤ R := by
    intro z hz
    simpa using (hr (show z ∈ shell U (J (x,v)+1) from hz.trans_lt (lt_add_one _)))
  obtain ⟨w,wi,dw⟩ := integral_flow hs.locallyLipschitz (x,v) hJ hm
  exact ⟨fun t => (w t).1,fun t => (w t).2,congrArg Prod.fst wi,congrArg Prod.snd wi,
    fun t => (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (dw t),
    fun t => (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (dw t)⟩

assert_kernel_only Confining.complete

end TetraStereo.Engine.RingSaddle.Passage
end
