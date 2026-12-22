import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderPointParity
import TetraStereo.Engine.RingRotorRefRouteParity
import TetraStereo.Engine.RingRotorRefModePhase

/-! # Restriction of complete gradient flows to autonomous projected coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G : X → X} {U V : X → ℝ} {W : Submodule ℝ X}
  {A T : X →L[ℝ] X} {L : Set ℝ} {τ h ν : ℝ}

open Refocus SpringRange

def part (W : Submodule ℝ X) (G : X → X) (x : W) : W := W.orthogonalProjection (G x)

def localPotential (W : Submodule ℝ X) (V : X → ℝ) (x : W) := V x - V 0

theorem part_work (hw : Work G V) (W : Submodule ℝ X) :
    Work (part W G) (localPotential W V) := by
  intro x
  have h := ((hw (x : X)).comp x W.subtypeL.hasFDerivAt).sub_const (V 0)
  convert h using 1
  ext y
  change ⟪-W.orthogonalProjection (G x),y⟫_ℝ = ⟪-G x,(y : X)⟫_ℝ
  rw [inner_neg_left,inner_neg_left,real_inner_comm y,real_inner_comm (y : X),
    Submodule.inner_orthogonalProjection_eq_of_mem_left]

theorem part_smooth (hf : ContDiff ℝ 1 G) (W : Submodule ℝ X) : ContDiff ℝ 1 (part W G) :=
  W.orthogonalProjection.contDiff.comp (hf.comp W.subtypeL.contDiff)

theorem part_motion (aut : ∀ x : X, W.orthogonalProjection (G x) =
    part W G (W.orthogonalProjection x)) {q p : ℝ → X} (m : Motion G q p) :
    Motion (part W G) (W.orthogonalProjection ∘ q) (W.orthogonalProjection ∘ p) := by
  constructor
  · intro t
    exact W.orthogonalProjection.hasFDerivAt.comp_hasDerivAt t (m.position t)
  · intro t
    rw [Function.comp_apply,← aut]
    exact W.orthogonalProjection.hasFDerivAt.comp_hasDerivAt t (m.velocity t)

theorem part_complete (hc : Complete G)
    (aut : ∀ x : X, W.orthogonalProjection (G x) = part W G (W.orthogonalProjection x)) :
    Complete (part W G) := by
  intro x y
  obtain ⟨q,p,hq,hp,m⟩ := hc x y
  exact ⟨_,_,by simp [hq],by simp [hp],part_motion aut m⟩

theorem part_phase (hc : Complete G) (hf : ContDiff ℝ 1 G)
    (aut : ∀ x : X, W.orthogonalProjection (G x) = part W G (W.orthogonalProjection x))
    (z : W × W) (t : ℝ) :
    (part_complete hc aut).atTime t z =
      (W.orthogonalProjection (hc.atTime t (z.1,z.2)).1,
       W.orthogonalProjection (hc.atTime t (z.1,z.2)).2) := by
  have e := (part_complete hc aut).actual (part_smooth hf W)
    (part_motion aut (hc.run (z.1,z.2))) t
  simpa [Complete.atTime,hc.start] using e

assert_kernel_only part
assert_kernel_only localPotential
assert_kernel_only part_work
assert_kernel_only part_smooth
assert_kernel_only part_motion
assert_kernel_only part_complete
assert_kernel_only part_phase

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
