import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphSpectrum
import TetraStereo.Engine.RingRotorRefStressAffine
import TetraStereo.Engine.RingRotorRefSurveyTime

/-! # Load operators of matrix-valued edge corrections -/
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

namespace Graph
variable {p : ι → Stretch} {C : ι → Y →L[ℝ] Y} {g : ι → Y → Y}

def load (J : ι → X →L[ℝ] Y) (C : ι → Y →L[ℝ] Y) : X →L[ℝ] X :=
  ∑ i, (J i).adjoint.comp ((C i).comp (J i))

theorem load_apply (x : X) : load J C x = assembled J (fun i => C i) x := by
  simp [load,ContinuousLinearMap.sum_apply,assembled]

theorem negative (hc : ∀ i, (C i).toLinearMap.IsSymmetric) :
    (-load J C).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪-load J C x,y⟫_ℝ = ⟪x,-load J C y⟫_ℝ
  simp only [inner_neg_left,inner_neg_right,load_apply,assembled,sum_inner,inner_sum,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => hc i _ _)

theorem zero : Stretch.force J p 0 = 0 := by
  simp [Stretch.force,assembled,Stretch.pull_zero]

theorem affine
    (he : ∀ i y, (p i).pull y - g i y = C i y + ((p i).pull 0 - g i 0)) (x : X) :
    assembled J g x = Stretch.force J p x + (-load J C) x + assembled J g 0 := by
  have hh (i : ι) (y : Y) : g i y = (p i).pull y + -(C i y) + g i 0 := by
    rw [← sub_sub_cancel ((p i).pull y) (g i y),he,Stretch.pull_zero]
    abel
  simp only [Stretch.force,ContinuousLinearMap.neg_apply,load_apply,assembled,map_zero]
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hh,map_add,map_add,map_neg]

theorem realize : assembled J (fun i y => (p i).pull y + -(C i y)) =
    fun x => Stretch.force J p x + (-load J C) x := by
  funext x
  simp only [assembled,Stretch.force,ContinuousLinearMap.neg_apply,load_apply,
    map_add,map_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib]

/-- Off-diagonal polarization reads every load coefficient, including matrix entries. -/
theorem injective {Ω : Type} (B : Incidence Ω J) (he : ∀ x, load J C x = 0)
    (i : ι) (y : Y) : C i y = 0 := by
  classical
  obtain ⟨u,v,hu,hv,ho⟩ := B.simple i
  apply ext_inner_right ℝ
  intro z
  have e := congrArg (fun w => ⟪w,B.move v (-z)⟫_ℝ) (he (B.move u y))
  simp only [load_apply,assembled,sum_inner,ContinuousLinearMap.adjoint_inner_left,B.shift] at e
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · simpa [hu,hv] using e
  intro j _ hj
  rcases ho j hj with a|a <;> simp [a]

assert_kernel_only load
assert_kernel_only load_apply
assert_kernel_only negative
assert_kernel_only zero
assert_kernel_only affine
assert_kernel_only realize
assert_kernel_only injective
end Graph
end TetraStereo.Engine.RingSaddle.Passage
end
