import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRelease

/-!
# An invisible invariant subspace contains no force supported on a single edge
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


/-- Project a two-edge deformation onto the invariant subspace. The
compensating loading drops out, leaving a force on a single edge. -/
theorem Release.project (p : Release J a i z x) (hi : i ≠ a)
    (hd : ∀ u ∈ W, J a u = 0) (hv : ∀ u ∈ W, linearBonds J k u ∈ W)
    (hz : (J i).adjoint z ∈ W) :
    linearBonds J k (W.starProjection x) = (-k i) • (J i).adjoint z := by
  have h₁ : W.starProjection (linearBonds J k x) = (-k i) • (J i).adjoint z := by
    apply Submodule.eq_starProjection_of_mem_orthogonal (W.smul_mem _ hz)
    rw [p.linear hi,add_sub_cancel_left]
    exact (Wᗮ).smul_mem _ (anchor_orthogonal hd z)
  rw [← h₁]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hv _ (W.starProjection_apply_mem _))
  intro v h
  have hs (y : X) : ⟪linearBonds J k y,v⟫_ℝ = ⟪y,linearBonds J k v⟫_ℝ :=
    linearBonds_symm J k y v
  rw [inner_sub_left,hs,hs,← inner_sub_left]
  exact Submodule.starProjection_inner_eq_zero x _ (hv v h)

/-- An isolated load cannot take values in the invisible subspace. -/
theorem SingleLoop.no_edge (l : SingleLoop J a) (hi : i ≠ a)
    (hk : ∀ j, k j ≠ 0)
    (hd : ∀ u ∈ W, J a u = 0) (hv : ∀ u ∈ W, linearBonds J k u ∈ W)
    (hz : (J i).adjoint z ∈ W) : z = 0 := by
  obtain ⟨x,hx⟩ := l.release i hi z
  let w := W.starProjection x
  have ha : J a w = 0 := hd w (W.starProjection_apply_mem x)
  have hw : linearBonds J k w = (-k i) • (J i).adjoint z := hx.project hi hd hv hz
  have ho (j : ι) (hj : j ≠ i) : J j w = 0 := by
    by_cases h : j = a
    · exact h.symm ▸ ha
    obtain ⟨y,hy⟩ := l.release j h (J j w)
    have he : ⟪linearBonds J k y,w⟫_ℝ = ⟪y,linearBonds J k w⟫_ℝ :=
      linearBonds_symm J k y w
    rw [hw,hy.linear h,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_right,ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right,
      ha,hy.rest i hj.symm hi,inner_zero_right,inner_zero_left,mul_zero,mul_zero,add_zero] at he
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr (hk _)))
  have he : J i w = 0 := by
    have he := l.closes w
    rwa [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ h => ho j h)] at he
  have ht : ⟪x-w,(J i).adjoint z⟫_ℝ = 0 := Submodule.starProjection_inner_eq_zero x _ hz
  rw [ContinuousLinearMap.adjoint_inner_right,map_sub,hx.here,he,sub_zero] at ht
  exact inner_self_eq_zero.mp ht

assert_kernel_only Release.project
assert_kernel_only SingleLoop.no_edge

end TetraStereo.Engine.RingSaddle.Passage
end
