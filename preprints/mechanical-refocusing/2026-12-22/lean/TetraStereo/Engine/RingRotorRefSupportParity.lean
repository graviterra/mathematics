import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportSingle

/-!
# Parity and the two derivative groups in a position experiment
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal
namespace Extended

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n i : ℕ}
    {Q R : X × X → X}

theorem zero_even (hq : ContDiff ℝ ∞ Q) (neg : ∀ x, Q (-x) = -Q x) (hi : Even i)
    (v : Fin i → X × X) : iteratedFDeriv ℝ i Q 0 v = 0 := by
  let a := (-1:ℝ) • ContinuousLinearMap.id ℝ (X × X)
  have eq : Q ∘ a = -Q := funext fun x => by simp [a,neg]
  have b := a.iteratedFDeriv_comp_right hq 0 (i := i) (by exact mod_cast le_top)
  rw [eq,iteratedFDeriv_neg_apply,map_zero] at b
  have e := DFunLike.congr_fun b v
  rw [ContinuousMultilinearMap.neg_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at e
  change -iteratedFDeriv ℝ i Q 0 v = iteratedFDeriv ℝ i Q 0 (fun j => (-1:ℝ) • v j) at e
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => (-1:ℝ)) v,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,hi.neg_one_pow,one_smul] at e
  haveI : IsAddTorsionFree X := .of_isTorsionFree ℝ _
  exact neg_eq_self.mp e

theorem pure_eq (hq : ContDiff ℝ ∞ Q) (v : Fin i → X) :
    iteratedFDeriv ℝ i (fun x => Q (x,0)) 0 v =
      iteratedFDeriv ℝ i Q 0 (fun j => (v j,0)) := by
  let a := ContinuousLinearMap.inl ℝ X X
  change iteratedFDeriv ℝ i (Q ∘ a) 0 v = _
  rw [a.iteratedFDeriv_comp_right hq 0 (i := i) (by exact mod_cast le_top),map_zero]
  rfl

theorem mixed_eq (hq : ContDiff ℝ ∞ Q) (v : Fin i → X) (z : X × X) :
    iteratedFDeriv ℝ i (fun x => fderiv ℝ Q (x,0)) 0 v z =
      iteratedFDeriv ℝ (i+1) Q 0
        (Fin.snoc (α := fun _ => X × X) (fun j => (v j,0)) z) := by
  let a := ContinuousLinearMap.inl ℝ X X
  have df := (contDiff_infty_iff_fderiv.mp hq).2
  change iteratedFDeriv ℝ i (fderiv ℝ Q ∘ a) 0 v z = _
  rw [a.iteratedFDeriv_comp_right df 0 (i := i) (by exact mod_cast le_top),map_zero,
    iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  rfl

theorem first_eq (hq : ContDiff ℝ ∞ Q) (v : Fin i → X) (x : X) :
    iteratedFDeriv ℝ i (fun y => fderiv ℝ Q (y,0)) 0 v (x,0) =
      iteratedFDeriv ℝ (i+1) (fun y => Q (y,0)) 0
        (Fin.snoc (α := fun _ => X) v x) := by
  rw [mixed_eq hq,pure_eq hq]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

assert_kernel_only zero_even
assert_kernel_only pure_eq
assert_kernel_only mixed_eq
assert_kernel_only first_eq

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
