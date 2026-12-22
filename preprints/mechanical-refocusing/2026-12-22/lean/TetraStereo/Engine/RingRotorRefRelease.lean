import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefLoop

/-!
# Compensated displacements separate force laws on a cycle
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [Fintype ι] {J : ι → X →L[ℝ] Y} {a i : ι} {k : ι → ℝ} {T : X →L[ℝ] X}
    {W : Submodule ℝ X} {z : Y}


/-- Pull each edge force back to configuration space. No linearity or
smoothness of the individual edge laws is required in this definition. -/
def assembled (J : ι → X →L[ℝ] Y) (f : ι → Y → Y) (x : X) :=
  ∑ j, (J j).adjoint (f j (J j x))

/-- The linear force with positive edge stiffnesses. -/
def linearBonds (J : ι → X →L[ℝ] Y) (k : ι → ℝ) : X →L[ℝ] X :=
  ∑ j, (-k j) • ((J j).adjoint.comp (J j))

theorem linearBonds_apply (J : ι → X →L[ℝ] Y) (k : ι → ℝ) (x : X) :
    linearBonds J k x = assembled J (fun i y => (-k i) • y) x := by
  simp only [linearBonds,assembled,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,map_smul]

theorem linearBonds_symm (J : ι → X →L[ℝ] Y) (k : ι → ℝ) :
    (linearBonds J k).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪linearBonds J k x,y⟫_ℝ = ⟪x,linearBonds J k y⟫_ℝ
  simp only [linearBonds_apply,assembled,sum_inner,inner_sum,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right,
    real_inner_smul_left,real_inner_smul_right]

theorem Release.sum_pair (p : Release J a i z x) (hi : i ≠ a)
    (g : ι → Y → Y) (hg : ∀ j, g j 0 = 0) :
    assembled J g x = (J i).adjoint (g i z) + (J a).adjoint (g a (-z)) := by
  classical
  have he : ({i,a} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  unfold assembled
  rw [← Finset.sum_subset he]
  · simp only [Finset.sum_pair hi,p.here,p.anchor]
  · intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    rw [p.rest j hj.1 hj.2,hg,map_zero]

theorem Release.linear (p : Release J a i z x) (hi : i ≠ a) (k : ι → ℝ) :
    linearBonds J k x = (-k i) • (J i).adjoint z + (k a) • (J a).adjoint z := by
  rw [linearBonds_apply,p.sum_pair hi _ (by simp)]
  simp only [map_smul,map_neg,neg_smul,smul_neg,neg_neg]

omit [Fintype ι] in
theorem anchor_orthogonal (h : ∀ u ∈ W, J a u = 0) (z : Y) :
    (J a).adjoint z ∈ Wᗮ := by
  intro u hu
  rw [ContinuousLinearMap.adjoint_inner_right,h u hu,inner_zero_left]

assert_kernel_only linearBonds_apply
assert_kernel_only linearBonds_symm
assert_kernel_only Release.sum_pair
assert_kernel_only Release.linear
assert_kernel_only anchor_orthogonal

end TetraStereo.Engine.RingSaddle.Passage
end
