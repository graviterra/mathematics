import TetraStereo.Combinatorics.ChainFactorTower

/-! # Prefix-preserving equivalences are triangular

Every local action is a bijection of the current digit depending
only on the preceding digits. The inverse argument requires neither
equal radices nor finiteness of the digit types.
-/
namespace Graviterra.ChainFactor
open Function
noncomputable section
variable {m : ℕ} {D E : Fin m → Type}

def Triangular (f : (∀ i, D i) ≃ (∀ i, E i)) : Prop :=
  ∀ j x y, Same j (f x) (f y) ↔ Same j x y

theorem Same.trans {j : Fin (m+1)} {x y z : ∀ i, D i} (h : Same j x y)
    (k : Same j y z) : Same j x z := fun i hi => (h i hi).trans (k i hi)

theorem Same.symm {j : Fin (m+1)} {x y : ∀ i, D i} (h : Same j x y) : Same j y x :=
  fun i hi => (h i hi).symm

theorem before (i : Fin m) (x : ∀ j, D j) (a : D i) :
    Same i.castSucc (update x i a) x := by
  intro j hj
  exact update_of_ne (show j ≠ i from ne_of_lt (show j < i from hj)) _ _

namespace Triangular
variable {f : (∀ i, D i) ≃ (∀ i, E i)} (h : Triangular f)

include h
theorem inverse : Triangular f.symm := by
  intro j x y
  simpa using (h j (f.symm x) (f.symm y)).symm

theorem digit_eq (i : Fin m) {x y : ∀ j, D j} (prior : Same i.castSucc x y) :
    f x i = f y i ↔ x i = y i := by
  have k := h i.succ x y
  rw [same_step,same_step,and_iff_right prior,and_iff_right ((h _ _ _).mpr prior)] at k
  exact k

theorem back (i : Fin m) (x : ∀ j, D j) (a : D i) :
    f.symm (update (f x) i (f (update x i a) i)) i = a := by
  have w := ((h _ _ _).mpr (before i x a)).symm
  have u := (before i (f x) (f (update x i a) i)).trans w
  have z := (h.inverse.digit_eq i u).mpr (update_self _ _ _)
  rw [Equiv.symm_apply_apply,update_self] at z
  exact z

def symbol (i : Fin m) (x : ∀ j, D j) : D i ≃ E i where
  toFun a := f (update x i a) i
  invFun b := f.symm (update (f x) i b) i
  left_inv := h.back i x
  right_inv b := by
    have r := h.inverse.back i (f x) b
    rw [Equiv.symm_apply_apply] at r
    exact r

theorem local_action (i : Fin m) (x y : ∀ j, D j) (prior : Same i.castSucc x y) :
    h.symbol i x (y i) = f y i := by
  exact (h.digit_eq i ((before i x (y i)).trans prior)).mpr (update_self _ _ _)

theorem causal (i : Fin m) (x y : ∀ j, D j) (prior : Same i.castSucc x y) :
    h.symbol i x = h.symbol i y := by
  apply Equiv.ext
  intro a
  exact (h.digit_eq i ((before i x a).trans (prior.trans (before i y a).symm))).mpr
    ((update_self _ _ _).trans (update_self _ _ _).symm)

#print axioms inverse
#print axioms symbol
#print axioms local_action
#print axioms causal
end Triangular
end
end Graviterra.ChainFactor
