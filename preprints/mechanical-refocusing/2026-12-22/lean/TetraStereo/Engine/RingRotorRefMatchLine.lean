import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMatchMixed
import Mathlib.Tactic.Module

/-!
# Rotating a hidden spring in an arbitrary mixed network

The background has frequency one except on one dark unit vector.
Replacing that frequency by k is invisible at π exactly when k makes
an odd number of half turns. The axis can then be chosen freely.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus.Rotated

open Set Real
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {d x : X} {k : ℝ}

def background (d : X) (k : ℝ) : X →L[ℝ] X :=
  -ContinuousLinearMap.id ℝ X + (1-k^2) • (innerSL ℝ d).smulRight d

theorem apply_background (d : X) (k : ℝ) (x : X) :
    background d k x = -x + ((1-k^2)*⟪d,x⟫_ℝ) • d := by
  simp [background,smul_smul]

theorem symmetric (d : X) (k : ℝ) : (background d k).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪background d k x,y⟫_ℝ = ⟪x,background d k y⟫_ℝ
  rw [apply_background,apply_background,inner_add_left,inner_add_right,
    inner_neg_left,inner_neg_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm d x]
  ring

theorem on_axis (hu : ⟪d,d⟫_ℝ = 1) (k : ℝ) : background d k d = (-(k^2)) • d := by
  rw [apply_background,hu,mul_one]
  module

theorem mem_flipSpace (hd : T x = 0) (hk : 0 < k) (hf : cos (k*π) = -1)
    (hx : A x = (-(k^2)) • x) : x ∈ flipSpace A T {π} := by
  by_cases hz : x = 0
  · simp [hz]
  have hn := norm_ne_zero_iff.mpr hz
  have h : ‖x‖⁻¹ • x ∈ flipSpace A T {π} := by
    refine Submodule.subset_span ⟨k,⟨?_,by rw [map_smul,hd,smul_zero],hk,?_,?_⟩,
      π,mem_singleton _,hf⟩
    · rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
    · rw [map_smul,hx,smul_comm]
    · simpa using sin_eq_zero_iff_cos_eq.mpr (Or.inr hf)
  simpa only [smul_inv_smul₀ hn] using (flipSpace A T {π}).smul_mem ‖x‖ h

theorem full_kernel (hu : ⟪d,d⟫_ℝ = 1) (hd : T d = 0)
    (hk : 0 < k) (hf : cos (k*π) = -1) :
    resonantSpace (background d k) T {π} = LinearMap.ker T.toLinearMap ∧
    flipSpace (background d k) T {π} = LinearMap.ker T.toLinearMap := by
  have h₁ : resonantSpace (background d k) T {π} ≤ LinearMap.ker T.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,u⟩
    exact u.dark
  have h₂ : LinearMap.ker T.toLinearMap ≤ flipSpace (background d k) T {π} := by
    intro x hx
    change T x = 0 at hx
    have a := mem_flipSpace hd hk hf (on_axis hu k)
    let y := x - ⟪d,x⟫_ℝ • d
    have hy : T y = 0 := by simp [y,hx,hd]
    have hz : ⟪d,y⟫_ℝ = 0 := by rw [show y = _ from rfl,inner_sub_right,real_inner_smul_right,
      hu,mul_one,sub_self]
    have he : background d k y = (-((1:ℝ)^2)) • y := by simp [apply_background,hz]
    have b := mem_flipSpace hy one_pos (by simp) he
    exact (sub_add_cancel x (⟪d,x⟫_ℝ • d)) ▸
      (flipSpace (background d k) T {π}).add_mem b (Submodule.smul_mem _ _ a)
  exact ⟨le_antisymm h₁ (h₂.trans flipSpace_le),le_antisymm (flipSpace_le.trans h₁) h₂⟩

variable [FiniteDimensional ℝ X] {ι Y : Type}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  (s : Finset ι) (e : ι → Bond X Y)

/-- A common baseline for every choice of dark axis. -/
theorem dark_line_iff (hu : ⟪d,d⟫_ℝ = 1) (hd : detector s e d = 0) (hk : 0 < k) :
    observation (mixed s e (-ContinuousLinearMap.id ℝ X)) {π} =
      observation (mixed s e (background d k)) {π} ↔ cos (k*π) = -1 := by
  have id : -ContinuousLinearMap.id ℝ X = background d 1 := by simp [background]
  rw [id]
  constructor
  · intro he
    have r := mixed_split s e _ (symmetric d 1)
    have u := mixed_split s e _ (symmetric d k)
    have ax (j : ℝ) (hj : 0 < j) : Axis (mixed s e (background d j)) d j :=
      (mixed_split s e _ (symmetric d j)).axis d j (L := ∅)
        (resonance_add_detector.mpr ⟨hu,hd,hj,on_axis hu j,by simp⟩)
    have p := (ax 1 one_pos).lock r.complete (by simp) u.complete u.regular he π
      (mem_singleton _)
    have eq := (ax k hk).cosine_of_reads u.complete p (by rw [hu]; norm_num)
    simpa using eq.symm
  · intro hf
    have h₁ := full_kernel hu hd one_pos (by simp)
    have h₂ := full_kernel hu hd hk hf
    refine (fixed_bonds_iff s e _ _ (symmetric d 1) (symmetric d k)
      (subset_closure (mem_singleton π)) Real.pi_pos.ne').mpr
      ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm,fun x => ?_⟩
    rw [h₁.1]
    change detector s e _ = 0
    simp [apply_background,hd]

assert_kernel_only background
assert_kernel_only apply_background
assert_kernel_only symmetric
assert_kernel_only on_axis
assert_kernel_only mem_flipSpace
assert_kernel_only full_kernel
assert_kernel_only dark_line_iff

end TetraStereo.Engine.RingSaddle.Passage.Refocus.Rotated
end
