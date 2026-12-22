import TetraStereo.Gaussian.MatrixSlotsOperation

/-!
# Graviterra — exact finite rank of coordinate projections

Selecting k of the 2^N multiplicity rows has relative length k/2^N.
The calculation holds for the tensor stage and after repetition
on the whole frame product.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear Hat Function
variable {N m : ℕ} (h : N ≤ m) (A : Finset (Bits N))

abbrev select (A : Finset (Bits N)) : Mask (Bits N) :=
  fun p => if p ∈ A then some p else none

theorem project_at (x : Stage N m) (p : Bits N) :
    group h (slotMap h (select A) x) p = if p ∈ A then group h x p else 0 := by
  rw [group_slotMap,Mask.apply]
  unfold select
  split <;> rfl

theorem project_card :
    Nat.card (slotMap h (select A)).range = Nat.card (A → Block h) := by
  let g : (slotMap h (select A)).range → (A → Block h) :=
    fun x p => group h x.val p.val
  apply Nat.card_congr
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    apply Subtype.ext
    apply (group h).injective
    funext p
    by_cases hp : p ∈ A
    · exact congrFun e ⟨p,hp⟩
    change group h (slotMap h (select A) x) p = group h (slotMap h (select A) y) p
    rw [project_at,project_at,if_neg hp,if_neg hp]
  intro z
  let x := (group h).symm fun p => if hp : p ∈ A then z ⟨p,hp⟩ else 0
  refine ⟨⟨_,x,rfl⟩,?_⟩
  funext p
  change group h (slotMap h (select A) x) p.val = z p
  rw [project_at,if_pos p.property]
  unfold x
  rw [AddEquiv.apply_symm_apply,dif_pos p.property]

theorem project_size [Nontrivial (Stage N m)] :
    size (Stage N m) (slotMap h (select A)).range = (A.card : ℝ) / 2^N := by
  have full : Nat.card (Stage N m) = Nat.card (Block h) ^ (2^N) := by
    rw [Nat.card_congr (group h).toEquiv,Nat.card_fun,
      Nat.card_eq_fintype_card (α := Bits N),bits_card]
  have he := Hat.log_pos (Stage N m)
  rw [full,Nat.cast_pow,Real.log_pow] at he
  have hz : Real.log (Nat.card (Block h)) ≠ 0 := by
    intro e
    rw [e,mul_zero] at he
    exact lt_irrefl _ he
  unfold size
  rw [project_card,Nat.card_fun,Nat.card_eq_fintype_card (α := ↥A),Fintype.card_coe,
    full,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_mul_right _ _ hz]

theorem repeat_size {V : Type} [AddCommGroup V] [Finite V] [Nontrivial V]
    (I : Type) [Finite I] [Nonempty I] (F : AddMonoid.End V) :
    size (I → V) (repeatFrame I F).range = size V F.range := by
  have a := (size_self V).symm.trans (size_map V F)
  have b := (size_self (I → V)).symm.trans (size_map _ (repeatFrame I F))
  have c : size (I → V) (repeatFrame I F).ker = size V F.ker := defect_repeatFrame I F
  exact add_right_cancel ((congrArg (size (I → V) (repeatFrame I F).range + ·)
    c.symm).trans (b.symm.trans a))

#print axioms project_at
#print axioms project_card
#print axioms project_size
#print axioms repeat_size

end Graviterra.MatrixSlots
