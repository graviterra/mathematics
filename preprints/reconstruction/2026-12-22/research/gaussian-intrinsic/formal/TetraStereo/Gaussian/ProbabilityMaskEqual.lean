import TetraStereo.Gaussian.ProbabilityMaskDouble
import TetraStereo.Gaussian.ProbabilityMaskContent

/-!
# Graviterra — equivalence of equal-size regions

The maps implementing the equivalence are partial prefix reindexings.
Every region is also equivalent to two copies of itself in the ring
that preserves every stable arithmetic predicate.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter
variable {V : Type} [DecidableEq V] {P Q : Finset V}

theorem opposite (e : P ≃ Q) (x : V) :
    (move e x).bind (move e.symm) = if x ∈ P then some x else none := by
  by_cases h : x ∈ P
  · have b := (e ⟨x,h⟩).property
    simp [move,h,b]
  simp [move,h]

theorem support (e : P ≃ Q) (x : V) :
    (move e x).bind (fun y => if y ∈ Q then some y else none) = move e x := by
  by_cases h : x ∈ P
  · have b := (e ⟨x,h⟩).property
    simp [move,h,b]
  simp [move,h]

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop) {A B C : Region}
local notation "S" => gaussian I u hu
local notation "op" => operation I u hu
local notation "π₀" => proj I u hu

abbrev ring := ringOf (operation I u hu)

def Linked (A B : Region) : Prop := Link (ring I u hu) (π₀ A) (π₀ B)

theorem proj_mem (A : Region) : π₀ A ∈ ring I u hu := generator _ _

theorem idempotent (A : Region) : π₀ A * π₀ A = π₀ A :=
  inside I u hu (fun _ => Finset.Subset.refl _)

theorem distinct (d : ∀ n, Disjoint (A n) (B n)) : Separate (π₀ A) (π₀ B) :=
  ⟨outside I u hu d,outside I u hu (fun n => (d n).symm)⟩

theorem equal (e : ∀ n, (A n).card = (B n).card) : Linked I u hu A B := by
  let f (n) := Classical.choice (match_card (e n))
  let l : Family := fun n => move (f n)
  let r : Family := fun n => move (f n).symm
  refine ⟨op r,op l,generator _ _,generator _ _,?_,?_,?_,?_⟩
  · rw [operation_mul,proj]
    congr 1
    funext n p
    exact opposite (f n).symm p
  · rw [operation_mul,proj]
    congr 1
    funext n p
    exact opposite (f n) p
  · rw [proj,operation_mul]
    congr 1
    funext n p
    exact support (f n).symm p
  rw [proj,operation_mul]
  congr 1
  funext n p
  exact support (f n) p

theorem repeatable [Module ℚ (Space (gaussian I u hu))] (A : Region) :
    Doubles (ring I u hu) (π₀ A) :=
  doubles _ (proj_mem I u hu A) (idempotent I u hu A) (has I u hu A)

theorem Linked.self (A : Region) : Linked I u hu A A :=
  Link.refl (proj_mem I u hu A) (idempotent I u hu A)

variable {I u hu}
theorem Linked.reverse (a : Linked I u hu A B) : Linked I u hu B A := Link.symm a
theorem Linked.concat (a : Linked I u hu A B) (b : Linked I u hu B C) : Linked I u hu A C :=
  Link.trans a b

#print axioms opposite
#print axioms support
#print axioms proj_mem
#print axioms idempotent
#print axioms distinct
#print axioms equal
#print axioms repeatable
#print axioms Linked.self
#print axioms Linked.reverse
#print axioms Linked.concat

end Graviterra.ProbabilityMask
end
