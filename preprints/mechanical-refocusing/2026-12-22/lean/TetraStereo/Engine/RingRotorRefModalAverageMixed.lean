import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageGlobal

/-! # An even analytic potential with opposite signs on two scalar modes -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

namespace Average
open MvPolynomial Radial
variable {κ : Type} {p : MvPolynomial κ ℝ} {C : κ → ℝ → ℝ}
variable {F : X → X} {A : X →L[ℝ] X} {D : ℝ → X → X} {m : ℕ}
    {y v q b : ℝ → X} {x : X} {hc : Complete F}
open Fourier
variable {G B : X → X} {V : X → ℝ}

omit [FiniteDimensional ℝ X] in
theorem even_equilibrium (hw : Work F V) (even : ∀ x, V (-x) = V x) : F 0 = 0 := by
  have hz := line_reflection hw (-(F 0)) (F 0) (by intro t; rw [smul_neg,even]) 0
  simp only [zero_smul,inner_neg_left] at hz
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (show ⟪F 0,F 0⟫_ℝ = 0 by linarith)

theorem isotropic (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hw : Work F V) (even : ∀ x, V (-x) = V x) (r : ℝ)
    (mode : ∀ x, fderiv ℝ F 0 x = r • x)
    (hh : 0 < h) (rest : ∀ x, (hc.flow (x,0) h).2 = 0) :
    F = ⇑(fderiv ℝ F 0) ∧ ∀ x, V x = V 0 - ⟪fderiv ℝ F 0 x,x⟫_ℝ / 2 := by
  have b : Blocks (fderiv ℝ F 0) V (fun _ : Unit => r) (fun x _ => x) := by
    refine ⟨fun x => by simp,fun x _ => mode x,?_⟩
    intro x i a
    simp [mix,sign,even]
  have eq := b.rigid hc af hw (even_equilibrium hw even) rfl hh rest
  exact ⟨eq,quadratic hw eq⟩

/-- For two scalar blocks carrying opposite signs at the same time, a
central evenness hypothesis and energy conservation supply both flips.
Only rest launches enter the endpoint hypothesis. -/
theorem mixed_signs (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hw : Work F V) (even : ∀ x, V (-x) = V x) (r s : ℝ)
    (split : ∀ x, ∃ u v, x = u+v ∧ fderiv ℝ F 0 u = r • u ∧ fderiv ℝ F 0 v = s • v)
    (hh : 0 < h)
    (ends : ∀ u v, fderiv ℝ F 0 u = r • u → fderiv ℝ F 0 v = s • v →
      hc.flow (u+v,0) h = (u-v,0)) :
    F = ⇑(fderiv ℝ F 0) ∧ ∀ x, V x = V 0 - ⟪fderiv ℝ F 0 x,x⟫_ℝ / 2 := by
  choose u v eq hu hv using split
  have rest (x : X) : (hc.flow (x,0) h).2 = 0 := by
    exact (congrArg (fun z => (hc.flow (z,0) h).2) (eq x)).trans
      (congrArg Prod.snd (ends _ _ (hu x) (hv x)))
  have flip (x : X) (a b : ℝ) :
      V (a • u x - b • v x) = V (a • u x + b • v x) := by
    have z := ends (a • u x) (b • v x)
      (by rw [map_smul,hu,smul_comm]) (by rw [map_smul,hv,smul_comm])
    have e := (hc.run (a • u x + b • v x,0)).energy hw 0 h
    simpa only [z,hc.start,add_right_inj] using e
  let Z := fun x (i : Bool) => if i then u x else v x
  have B : Blocks (fderiv ℝ F 0) V (fun i : Bool => if i then r else s) Z := by
    refine ⟨fun x => ?_,fun x i => ?_,?_⟩
    · simpa [Fintype.sum_bool,Z] using (eq x).symm
    · cases i
      · exact hv x
      · exact hu x
    intro x i a
    cases i
    · simpa [mix,Fintype.sum_bool,Z,sign,sub_eq_add_neg] using flip x (a true) (a false)
    · have hz := (even (a true • u x - a false • v x)).trans (flip x (a true) (a false))
      simpa [mix,Fintype.sum_bool,Z,sign,sub_eq_add_neg,add_comm] using hz
  have eh := B.rigid hc af hw (even_equilibrium hw even) rfl hh rest
  exact ⟨eh,quadratic hw eh⟩

assert_kernel_only even_equilibrium
assert_kernel_only isotropic
assert_kernel_only mixed_signs
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
