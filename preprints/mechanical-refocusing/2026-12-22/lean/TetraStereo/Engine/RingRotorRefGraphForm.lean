import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphFubini

/-! # Generic weighted frame operators and prescribed tests -/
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

namespace Generic
variable {d v x y : X} {K : X →ₗ[ℝ] X} {ρ a t : ℝ}

open MeasureTheory
variable (D : ι → X)

def form (k : ι → ℝ) : X →ₗ[ℝ] X :=
  ∑ i, (k i) • (innerSL ℝ (D i)).toLinearMap.smulRight (D i)

omit [FiniteDimensional ℝ X] in
theorem form_apply (k : ι → ℝ) (x : X) :
    form D k x = ∑ i, (k i * ⟪D i,x⟫_ℝ) • D i := by
  simp only [form,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe,innerSL_apply_apply,mul_smul]

omit [FiniteDimensional ℝ X] in
theorem form_symm (k : ι → ℝ) : (form D k).IsSymmetric := by
  intro x y
  simp only [form_apply,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm x]
  ring

omit [FiniteDimensional ℝ X] in
theorem update [DecidableEq ι] (k : ι → ℝ) (i : ι) (t : ℝ) (hx : ⟪D i,x⟫_ℝ = 1) :
    form D (Function.update k i t) x = form D (Function.update k i 0) x + t • D i := by
  rw [← sub_eq_iff_eq_add',form_apply,form_apply,← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [hx]
  intro j _ hj
  simp [Function.update_of_ne hj]

omit [FiniteDimensional ℝ X] in
theorem cont {E : Type} [TopologicalSpace E] {k : E → ι → ℝ} {z : E → X}
    (hk : Continuous k) (hz : Continuous z) : Continuous (fun y => form D (k y) (z y)) := by
  simp only [form_apply]
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i |>.comp hk).mul (continuous_const.inner hz)).smul continuous_const

variable (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]

theorem misses (i : ι) [NoAtoms (μ i)] (hv : ⟪v,D i⟫_ℝ ≠ 0) :
    ∀ᵐ k ∂Measure.pi μ, ∀ a : ℝ, ∀ x : X, ⟪D i,x⟫_ℝ = 1 → form D k x = a • x → ⟪v,x⟫_ℝ ≠ 0 := by
  classical
  let R := fun (k : ι → ℝ) (z : ℝ × X) =>
    ⟪D i,z.2⟫_ℝ = 1 ∧ ⟪v,z.2⟫_ℝ = 0 ∧ form D k z.2 = z.1 • z.2
  have closed : IsClosed {z : (ι → ℝ) × ℝ × X | R z.1 z.2} := by
    exact (isClosed_eq (continuous_const.inner continuous_snd.snd) continuous_const).inter
      ((isClosed_eq (continuous_const.inner continuous_snd.snd) continuous_const).inter
        (isClosed_eq (cont D continuous_fst continuous_snd.snd)
          (continuous_snd.fst.smul continuous_snd.snd)))
  have hf (k : ι → ℝ) : {t | ∃ z, R (Function.update k i t) z}.Finite := by
    apply (one (form_symm D (Function.update k i 0)) hv).subset
    rintro t ⟨⟨a,x⟩,hx,hv,he⟩
    exact ⟨a,x,hx,hv,(update D k i t hx).symm.trans he⟩
  filter_upwards [fubini μ i (projection R closed) hf] with k hk
  exact fun a x hx he hz => hk ⟨(a,x),hx,hz,he⟩

theorem ratio (i : ι) [NoAtoms (μ i)] (hρ : ρ ≠ 0) (hn : ρ ≠ 1) :
    ∀ᵐ k ∂Measure.pi μ, ∀ a : ℝ, ∀ x y : X, ⟪D i,x⟫_ℝ = 1 → ⟪D i,y⟫_ℝ = 1 →
      form D k x = a • x → form D k y ≠ (ρ*a) • y := by
  classical
  let R := fun (k : ι → ℝ) (z : ℝ × X × X) =>
    ⟪D i,z.2.1⟫_ℝ = 1 ∧ ⟪D i,z.2.2⟫_ℝ = 1 ∧
    form D k z.2.1 = z.1 • z.2.1 ∧ form D k z.2.2 = (ρ*z.1) • z.2.2
  have closed : IsClosed {z : (ι → ℝ) × ℝ × X × X | R z.1 z.2} := by
    refine IsClosed.inter (isClosed_eq (continuous_const.inner continuous_snd.snd.fst) continuous_const) ?_
    refine IsClosed.inter (isClosed_eq (continuous_const.inner continuous_snd.snd.snd) continuous_const) ?_
    exact (isClosed_eq (cont D continuous_fst continuous_snd.snd.fst)
      (continuous_snd.fst.smul continuous_snd.snd.fst)).inter
      (isClosed_eq (cont D continuous_fst continuous_snd.snd.snd)
        ((continuous_const.mul continuous_snd.fst).smul continuous_snd.snd.snd))
  have hf (k : ι → ℝ) : {t | ∃ z, R (Function.update k i t) z}.Finite := by
    apply (two (form_symm D (Function.update k i 0)) (D i) hρ hn).subset
    rintro t ⟨⟨a,x,y⟩,hx,hy,ex,ey⟩
    exact ⟨a,x,y,hx,hy,(update D k i t hx).symm.trans ex,(update D k i t hy).symm.trans ey⟩
  filter_upwards [fubini μ i (projection R closed) hf] with k hk
  exact fun a x y hx hy ex ey => hk ⟨(a,x,y),hx,hy,ex,ey⟩

assert_kernel_only form
assert_kernel_only form_apply
assert_kernel_only form_symm
assert_kernel_only update
assert_kernel_only cont
assert_kernel_only misses
assert_kernel_only ratio
end Generic
end TetraStereo.Engine.RingSaddle.Passage
end
