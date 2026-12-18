import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.NormNum

/-! In the finite exterior model, one letter means occupied and
each of the other m−1 letters means empty. The following are actual
counts of strings, before division by the ambient dimension. -/
namespace Graviterra.RareLaw
open Finset
variable {α β : Type*} [Fintype α] [Fintype β]

def occupied {m : ℕ} [NeZero m] (f : α → Fin m) :=
  univ.filter (fun i => f i = 0)

theorem fiber [DecidableEq α] (m : ℕ) [NeZero m] (s : Finset α) :
    (univ.filter fun f : α → Fin m => occupied f = s).card =
      (m-1)^(Fintype.card α - s.card) := by
  let A := fun i => if i ∈ sᶜ then ({0} : Finset (Fin m))ᶜ else {0}
  have e : (univ.filter fun f : α → Fin m => occupied f = s) = Fintype.piFinset A := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,Finset.ext_iff,
      occupied,A,mem_compl]
    exact forall_congr' fun i => by by_cases h : i ∈ s <;> simp [h]
  rw [e,Fintype.card_piFinset]
  have c (i) : (A i).card = if i ∈ sᶜ then m-1 else 1 := by
    unfold A
    split <;> simp [card_compl]
  simp only [c,prod_ite_mem_eq,prod_const,card_compl]

theorem degree (m d k : ℕ) [NeZero m] :
    (univ.filter fun f : Fin d → Fin m => (occupied f).card = k).card =
      d.choose k * (m-1)^(d-k) := by
  let X := univ.filter fun f : Fin d → Fin m => (occupied f).card = k
  let C := powersetCard k (univ : Finset (Fin d))
  have maps : Set.MapsTo (occupied (m := m)) (X : Set (Fin d → Fin m)) C := by
    intro f hf
    change occupied f ∈ powersetCard k (univ : Finset (Fin d))
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hf).2⟩
  have h (s) (hs : s ∈ C) :
      (X.filter fun f => occupied f = s).card = (m-1)^(d-k) := by
    have eq : X.filter (fun f => occupied f = s) =
        univ.filter (fun f : Fin d → Fin m => occupied f = s) := by
      ext f
      simp only [X,mem_filter,mem_univ,true_and]
      exact and_iff_right_of_imp (fun e => by rw [e]; exact (mem_powersetCard.mp hs).2)
    rw [eq,fiber,Fintype.card_fin,(mem_powersetCard.mp hs).2]
  rw [card_eq_sum_card_fiberwise maps,Finset.sum_congr rfl h,Finset.sum_const,Nat.nsmul_eq_mul]
  simp [C,card_powersetCard]

/-- Four-direction OR. High means that at least one direction is occupied. -/
def isHigh {m : ℕ} [NeZero m] (f : Fin 4 → Fin m) : Prop := (occupied f).card ≠ 0

instance {m : ℕ} [NeZero m] (f : Fin 4 → Fin m) : Decidable (isHigh f) :=
  inferInstanceAs (Decidable ((occupied f).card ≠ 0))

theorem high (m : ℕ) [NeZero m] :
    (univ.filter fun f : Fin 4 → Fin m => isHigh f).card = m^4 - (m-1)^4 := by
  have h := card_filter_add_card_filter_not (s := univ)
    (fun f : Fin 4 → Fin m => (occupied f).card = 0)
  rw [degree,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  simp only [Nat.choose_zero_right,one_mul,Nat.sub_zero] at h
  unfold isHigh
  exact Nat.eq_sub_of_add_eq' h

theorem high_add (m : ℕ) [NeZero m] :
    (univ.filter fun f : Fin 4 → Fin m => isHigh f).card + (m-1)^4 = m^4 := by
  rw [high]
  exact Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

theorem pieces (m : ℕ) [NeZero m] :
    (univ.filter fun f : Fin 13 → Fin m => (occupied f).card = 0).card = (m-1)^13 ∧
    (univ.filter fun f : Fin 13 → Fin m => (occupied f).card = 1).card = 13*(m-1)^12 ∧
    (univ.filter fun f : Fin 13 → Fin m => 2 ≤ (occupied f).card).card +
      ((m-1)^13 + 13*(m-1)^12) = m^13 := by
  have a : (univ.filter fun f : Fin 13 → Fin m => (occupied f).card = 0).card =
      (m-1)^13 := by rw [degree]; simp
  have b : (univ.filter fun f : Fin 13 → Fin m => (occupied f).card = 1).card =
      13*(m-1)^12 := by rw [degree,Nat.choose_one_right]
  refine ⟨a,b,?_⟩
  have g := card_filter_add_card_filter_not (s := univ)
    (fun f : Fin 13 → Fin m => (occupied f).card = 0)
  have h := card_filter_add_card_filter_not
    (s := univ.filter fun f : Fin 13 → Fin m => (occupied f).card ≠ 0)
    (fun f => (occupied f).card = 1)
  have e : ((univ.filter fun f : Fin 13 → Fin m => (occupied f).card ≠ 0).filter
      fun f => (occupied f).card = 1) =
      (univ.filter fun f : Fin 13 → Fin m => (occupied f).card = 1) := by
    ext f
    simp only [mem_filter,mem_univ,true_and]
    omega
  have z : ((univ.filter fun f : Fin 13 → Fin m => (occupied f).card ≠ 0).filter
      fun f => ¬ (occupied f).card = 1) =
      (univ.filter fun f : Fin 13 → Fin m => 2 ≤ (occupied f).card) := by
    ext f
    simp only [mem_filter,mem_univ,true_and]
    omega
  rw [a,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at g
  rw [e,z,b] at h
  rw [Nat.add_comm]
  rw [Nat.add_assoc,h]
  exact g

theorem tail (m : ℕ) [NeZero m] :
    (univ.filter fun f : Fin 13 → Fin m => 2 ≤ (occupied f).card).card +
      ((m-1)^13 + 13*(m-1)^12) = m^13 := (pieces m).2.2

#print axioms fiber
#print axioms degree
#print axioms high
#print axioms pieces
#print axioms tail
#print axioms high_add
end Graviterra.RareLaw

namespace Graviterra.RareLaw
open Finset
variable {α β : Type*} [Fintype α] [Fintype β]

/-- A disjoint coordinate partition factors the counting measure for
arbitrary events on both factors, including complete occupied patterns. -/
theorem tensor [DecidableEq α] [DecidableEq β] (m : ℕ) (A : Finset (α → Fin m)) (B : Finset (β → Fin m)) :
    (univ.filter fun f : α ⊕ β → Fin m =>
      (fun i => f (.inl i)) ∈ A ∧ (fun j => f (.inr j)) ∈ B).card = A.card * B.card := by
  classical
  rw [← card_product]
  apply card_equiv (Equiv.sumArrowEquivProdArrow α β (Fin m))
  intro f
  simp only [mem_filter,mem_univ,true_and,mem_product]
  rfl

theorem supportTensor [DecidableEq α] [DecidableEq β] (m : ℕ) [NeZero m]
    (A : Finset α) (B : Finset β) :
    (univ.filter fun f : α ⊕ β → Fin m =>
      occupied (fun i => f (.inl i)) = A ∧ occupied (fun j => f (.inr j)) = B).card =
    (m-1)^(Fintype.card α - A.card) * (m-1)^(Fintype.card β - B.card) := by
  simpa only [mem_filter,mem_univ,true_and,fiber] using tensor m
    (univ.filter fun f : α → Fin m => occupied f = A)
    (univ.filter fun f : β → Fin m => occupied f = B)

noncomputable def split13 (m : ℕ) :
    (Fin 13 → Fin m) ≃ (Fin 3 → Fin 4 → Fin m) × Fin m :=
  let e : Fin 13 ≃ (Fin 3 × Fin 4) ⊕ Unit := Fintype.equivOfCardEq (by simp)
  (Equiv.arrowCongr e (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.funUnique _ _)))

/-- Three four-direction slots and one spare letter. The joint
count is exactly the product of event counts times m. -/
theorem three (m : ℕ) (A : Fin 3 → Finset (Fin 4 → Fin m)) :
    (univ.filter fun f : Fin 13 → Fin m => ∀ i, (split13 m f).1 i ∈ A i).card =
    (∏ i, (A i).card) * m := by
  rw [← Fintype.card_piFinset]
  have e := card_product (Fintype.piFinset A) (univ : Finset (Fin m))
  rw [card_univ,Fintype.card_fin] at e
  refine Eq.trans ?_ e
  apply card_equiv (split13 m)
  intro f
  simp only [mem_filter,mem_univ,true_and,mem_product,and_true,Fintype.mem_piFinset]

def event (m : ℕ) [NeZero m] (b : Bool) : Finset (Fin 4 → Fin m) :=
  if b then univ.filter isHigh else univ.filter (fun f => (occupied f).card = 0)

theorem eventCard (m : ℕ) [NeZero m] (b : Bool) :
    (event m b).card = if b then m^4 - (m-1)^4 else (m-1)^4 := by
  cases b
  · change (univ.filter fun f : Fin 4 → Fin m => (occupied f).card = 0).card = (m-1)^4
    rw [degree]; simp
  · exact high m

theorem joint (m : ℕ) [NeZero m] (pattern : Fin 3 → Bool) :
    (univ.filter fun f : Fin 13 → Fin m =>
      ∀ i, (split13 m f).1 i ∈ event m (pattern i)).card =
    (∏ i, if pattern i then m^4 - (m-1)^4 else (m-1)^4) * m := by
  rw [three m (fun i => event m (pattern i))]
  simp only [eventCard]

#print axioms tensor
#print axioms supportTensor
#print axioms joint
end Graviterra.RareLaw
