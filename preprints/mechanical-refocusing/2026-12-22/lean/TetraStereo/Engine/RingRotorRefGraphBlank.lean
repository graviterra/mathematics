import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphResonance

/-! # One missing pair and two site readings exclude a centered discrepancy -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
variable {p : ι → Stretch} {Ω : Type}
variable {C : ι → Y →L[ℝ] Y}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ι → E} {k : ι → ℝ} {x y : X} {a b : ℝ}

namespace Generic
open MeasureTheory

omit [FiniteDimensional ℝ X] in
theorem potential (hw : Work F U) (u : X)
    (h : ∀ t : ℝ, ∀ x, F (x + t • u) = F x) (x : X) :
    ⟪u,F x - F 0⟫_ℝ = 0 := by
  have eq (t : ℝ) : U (x+t • u) - U x = U (t • u) - U 0 := by
    let g := fun r : ℝ => U (r • x + t • u) - U (r • x)
    have hd (r : ℝ) : HasDerivAt g 0 r := by
      have d : HasDerivAt (fun r : ℝ => r • x) x r := by
        simpa using (hasDerivAt_id' r).smul_const x
      simpa only [g,Function.comp_def,innerSL_apply_apply,h,sub_self] using
        ((hw _).comp_hasDerivAt r (d.add_const (t • u))).sub ((hw _).comp_hasDerivAt r d)
    simpa [g] using is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) 1 0
  have d : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have e := ((hw _).comp_hasDerivAt 0 (d.const_add x)).sub_const (U x)
  have f := ((hw _).comp_hasDerivAt 0 d).sub_const (U 0)
  simp only [Function.comp_def,eq] at e f
  have r := e.unique f
  simp only [zero_smul,add_zero,innerSL_apply_apply,inner_neg_left,neg_inj] at r
  rw [real_inner_comm,inner_sub_left,r,sub_self]

variable (B : Incidence Ω J) {f g : ι → Y → Y} {u v : Ω} {W : Submodule ℝ X}

include B in
theorem isolate (hc : ∀ x, assembled J f x - assembled J g x =
    assembled J f 0 - assembled J g 0) (i : ι) (z : Y) : f i z - g i z = f i 0 - g i 0 := by
  classical
  obtain ⟨u,v,hu,hv,ho⟩ := B.simple i
  apply ext_inner_right ℝ
  intro y
  have e := congrArg (fun w => ⟪w,B.move v (-y)⟫_ℝ)
    (sub_eq_zero.mpr (hc (B.move u z)))
  simp only [assembled,← Finset.sum_sub_distrib,sum_inner,map_zero,
    inner_sub_left,ContinuousLinearMap.adjoint_inner_left,B.shift] at e
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · simpa [hu,hv,inner_sub_left,sub_eq_zero] using e
  intro j _ hj
  rcases ho j hj with h|h <;> simp [h]

theorem blank (gap : ∀ i, B.s u i = 0 ∨ B.s v i = 0)
    (x : X) (z t : Y) :
    ⟪B.move v t,assembled J f (x+B.move u z)⟫_ℝ = ⟪B.move v t,assembled J f x⟫_ℝ := by
  simp only [assembled,inner_sum,ContinuousLinearMap.adjoint_inner_right,map_add,B.shift]
  apply Finset.sum_congr rfl
  intro i _
  rcases gap i with h|h <;> simp [h]

theorem missing (gap : ∀ i, B.s u i = 0 ∨ B.s v i = 0)
    (hu : ∀ x ∈ W, (∀ z, ⟪B.move u z,x⟫_ℝ = 0) → x = 0)
    (hv : ∀ x ∈ W, (∀ z, ⟪B.move v z,x⟫_ℝ = 0) → x = 0)
    (hf : Work (assembled J f) U) (hg : Work (assembled J g) V)
    (hq : ∀ x, assembled J f x - assembled J g x ∈ W)
    (i : ι) (y : Y) : f i y - g i y = f i 0 - g i 0 := by
  apply isolate B _ i y
  intro x
  apply sub_eq_zero.mp
  apply hu _ (W.sub_mem (hq _) (hq _))
  intro z
  apply potential (hf.minus hg) _ _ x
  intro t w
  rw [← map_smul]
  apply sub_eq_zero.mp
  apply hv _ (W.sub_mem (hq _) (hq _))
  intro b
  rw [inner_sub_right,inner_sub_right,inner_sub_right,blank B gap,blank B gap,sub_self]

assert_kernel_only potential
assert_kernel_only isolate
assert_kernel_only blank
assert_kernel_only missing
end Generic
end TetraStereo.Engine.RingSaddle.Passage
end
