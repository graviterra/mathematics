import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteBlock

/-!
# Replacing one spring block by a prescribed diagonal law
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Endpoint Refocus
open scoped InnerProductSpace Topology

namespace SpringRange
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {A T P S D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L : Set ℝ}
  {h t k j : ℝ} {x y z d : X} {E : Submodule ℝ X} {b : Bool}

theorem projected (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (e : E = block A T L b) (x : X) : E.starProjection (F x) = A (E.starProjection x) := by
  have inv := block_invariant r hl hn e
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (inv _ (E.starProjection_apply_mem x))
  intro z hz
  have eq : ⟪A (E.starProjection x),z⟫_ℝ = ⟪E.starProjection x,A z⟫_ℝ := r.symm _ _
  rw [inner_sub_left,real_inner_comm z (F x),
    r.project z (quiet_dark hl hn (block_quiet r hl hn e hz)),
    eq,real_inner_comm x (A z),← inner_sub_left]
  exact Submodule.starProjection_inner_eq_zero x _ (inv z hz)

theorem symm_part (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (e : E = block A T L b) : (A.comp E.starProjection).toLinearMap.IsSymmetric := by
  intro x y
  have eq (u : X) : E.starProjection (A (E.starProjection u)) = A (E.starProjection u) :=
    Submodule.starProjection_eq_self_iff.mpr
      (block_invariant r hl hn e _ (E.starProjection_apply_mem u))
  change ⟪A (E.starProjection x),y⟫_ℝ = ⟪x,A (E.starProjection y)⟫_ℝ
  calc
    _ = ⟪A (E.starProjection x),E.starProjection y⟫_ℝ := by
      rw [← E.inner_starProjection_left_eq_right,eq]
    _ = ⟪E.starProjection x,A (E.starProjection y)⟫_ℝ := r.symm _ _
    _ = _ := by rw [E.inner_starProjection_left_eq_right,eq]

variable {n : ℕ} (B : OrthonormalBasis (Fin n) ℝ E) (f : Fin n → ℝ)

def diagonal : X →L[ℝ] X :=
  ∑ i, (innerSL ℝ (B i : X)).smulRight (f i • (B i : X))

omit [FiniteDimensional ℝ X] in
theorem diagonal_apply (x : X) :
    diagonal B f x = ∑ i, (f i * ⟪(B i : X),x⟫_ℝ) • (B i : X) := by
  simp only [diagonal,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply,smul_smul,mul_comm]

omit [FiniteDimensional ℝ X] in
theorem diagonal_mem (x : X) : diagonal B f x ∈ E := by
  rw [diagonal_apply]
  exact E.sum_mem fun i _ => E.smul_mem _ (B i).property

omit [FiniteDimensional ℝ X] in
theorem diagonal_eigen (i : Fin n) : diagonal B f (B i : X) = f i • (B i : X) := by
  rw [diagonal_apply,Finset.sum_eq_single i]
  · rw [← E.coe_inner,B.inner_eq_one,mul_one]
  · intro j _ hne
    rw [← E.coe_inner,B.inner_eq_zero hne,mul_zero,zero_smul]
  · simp

omit [FiniteDimensional ℝ X] in
theorem diagonal_symm : (diagonal B f).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪diagonal B f x,y⟫_ℝ = ⟪x,diagonal B f y⟫_ℝ
  rw [diagonal_apply,diagonal_apply,sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (B i : X) x]
  ring

theorem diagonal_at {v : E}
    (he : ∀ i, ⟪B i,v⟫_ℝ = f i * ⟪B i,E.orthogonalProjection x⟫_ℝ) :
    diagonal B f x = (v : X) := by
  have eq := congrArg E.subtype (B.sum_repr' v)
  simp only [map_sum,map_smul,he,Submodule.inner_orthogonalProjection_eq_of_mem_left] at eq
  rw [diagonal_apply]
  exact eq

def correction (A : X →L[ℝ] X) : X →L[ℝ] X := -(diagonal B f) - A.comp E.starProjection

theorem corrected_eigen (A : X →L[ℝ] X) (i : Fin n) :
    (A + correction B f A) (B i : X) = -(f i) • (B i : X) := by
  rw [correction,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply,diagonal_eigen,ContinuousLinearMap.comp_apply,
    Submodule.starProjection_eq_self_iff.mpr (B i).property,neg_smul]
  abel

theorem correction_zero (A : X →L[ℝ] X) (hd : d ∈ Eᗮ) : correction B f A d = 0 := by
  simp [correction,diagonal_apply,fun i => hd _ (B i).property,
    (Submodule.starProjection_apply_eq_zero_iff E).mpr hd]

assert_kernel_only projected
assert_kernel_only symm_part
assert_kernel_only diagonal
assert_kernel_only diagonal_apply
assert_kernel_only diagonal_mem
assert_kernel_only diagonal_eigen
assert_kernel_only diagonal_symm
assert_kernel_only diagonal_at
assert_kernel_only correction
assert_kernel_only corrected_eigen
assert_kernel_only correction_zero

end SpringRange

end TetraStereo.Engine.RingSaddle.Passage
end
