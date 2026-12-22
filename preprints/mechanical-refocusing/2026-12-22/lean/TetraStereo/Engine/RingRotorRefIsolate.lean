import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCut

/-!
# Recovering all force laws up to constant offsets on a simple ring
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

variable {f₁ f₂ g : ι → Y → Y}

theorem SingleLoop.lock (l : SingleLoop J a)
    (hg : ∀ j, g j 0 = 0) (hs : ∀ x, assembled J g x ∈ W)
    (hd : ∀ u ∈ W, J a u = 0) (hv : ∀ u ∈ W, linearBonds J k u ∈ W)
    (hk : ∀ j, k j ≠ 0) : ∀ i z, g i z = 0 := by
  have ha (t : Y) : g a t = 0 := by
    obtain ⟨i,hi,ho⟩ := l.disjoint
    obtain ⟨x,hx⟩ := l.release i hi (-t)
    have hz := hd _ (hs x)
    rw [hx.sum_pair hi g hg,map_add,ho,zero_add,neg_neg] at hz
    apply l.anchor_injective
    refine inner_self_eq_zero.mp (show ⟪(J a).adjoint (g a t),(J a).adjoint (g a t)⟫_ℝ = 0 from ?_)
    rw [ContinuousLinearMap.adjoint_inner_left,hz,inner_zero_right]
  intro i t
  by_cases he : i = a
  · rw [he,ha]
  obtain ⟨x,hx⟩ := l.release i he t
  apply l.no_edge he hk hd hv
  have hh := hs x
  rwa [hx.sum_pair he g hg,ha,map_zero,add_zero] at hh

/-- A difference between two collections of edge laws can only be
constant on each edge, if it always lies in an invariant subspace
that leaves the anchor unchanged. -/
theorem SingleLoop.rigid (l : SingleLoop J a)
    (hs : ∀ x, assembled J f₁ x - assembled J f₂ x ∈ W)
    (hd : ∀ u ∈ W, J a u = 0) (hv : ∀ u ∈ W, linearBonds J k u ∈ W)
    (hk : ∀ j, k j ≠ 0) (i : ι) (t : Y) :
    f₁ i t - f₂ i t = f₁ i 0 - f₂ i 0 := by
  apply sub_eq_zero.mp
  let g := fun j y => (f₁ j y - f₂ j y) - (f₁ j 0 - f₂ j 0)
  change g i t = 0
  refine l.lock (fun j => by simp [g]) ?_ hd hv hk i t
  intro x
  simpa only [g,assembled,map_sub,Finset.sum_sub_distrib,map_zero] using W.sub_mem (hs x) (hs 0)

assert_kernel_only SingleLoop.lock
assert_kernel_only SingleLoop.rigid

end TetraStereo.Engine.RingSaddle.Passage
end
