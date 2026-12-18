import TetraStereo.Combinatorics.PolarSquare
import Mathlib.Data.Real.Basic

/-! Numerator of the three-score error on the three degree sectors
(empty, one occupied direction, at least two occupied directions).
These are rational cuts and unnormalized real rank pairings. -/
namespace Graviterra.RareRanks
open Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
local notation "S" => Submodule ℚ V

def overlap (A B : S) : ℝ := finrank ℚ ↥(A ⊓ B)
abbrev Chain (V : Type*) [AddCommGroup V] [Module ℚ V] := Fin 3 → Submodule ℚ V

/-- The two products of differences are expanded symmetrically. -/
def cell (A B C D : S) := overlap A C + overlap B D - overlap A D - overlap B C
def cost (F G : Chain V) := ∑ i, ∑ j, cell (F i) (G i) (F j) (G j)

theorem cell_le (A B C D : S) : cell A B C D ≤ finrank ℚ V := by
  have a := Submodule.finrank_mono (inf_le_left : A ⊓ C ≤ A)
  have d := Submodule.finrank_mono (inf_le_right : B ⊓ D ≤ D)
  have h := Submodule.finrank_sup_add_finrank_inf_eq A D
  have k := Submodule.finrank_le (A ⊔ D)
  unfold cell overlap
  rw [sub_sub,sub_le_iff_le_add]
  norm_cast
  omega

theorem tail (F G : Chain V) : cost F G ≤ 9 * finrank ℚ V := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => cell_le (F i) (G i) (F j) (G j)
  unfold cost
  refine h.trans ?_
  simp
  linarith

omit [FiniteDimensional ℚ V] in
theorem empty (F : Chain V) : cost F F = 0 := by
  simp [cost,cell]

omit [FiniteDimensional ℚ V] in
theorem one (F G : Chain V) (j : Fin 3) (h : ∀ i, i ≠ j → F i = G i) :
    cost F G = (finrank ℚ (F j) : ℝ) + finrank ℚ (G j) - 2 * overlap (F j) (G j) := by
  unfold cost
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · unfold cell overlap
      rw [inf_idem,inf_idem,inf_comm (G j)]
      ring
    · intro i _ e
      rw [h i e]
      unfold cell
      ring
    · simp
  · intro i _ e
    rw [h i e]
    exact Finset.sum_eq_zero fun k _ => by unfold cell; ring
  · simp

/-- In the first exterior degree only one count cut can change. The
positive cut has codimension m, the negative cut dimension m. -/
theorem singleton (F G : Chain V) (j : Fin 3) (m : ℕ) (h : ∀ i, i ≠ j → F i = G i)
    (hs : (finrank ℚ (F j) ≤ m ∧ finrank ℚ (G j) ≤ m) ∨
      (finrank ℚ V ≤ finrank ℚ (F j) + m ∧ finrank ℚ V ≤ finrank ℚ (G j) + m)) :
    cost F G ≤ 2 * m := by
  rw [one F G j h,sub_le_iff_le_add]
  unfold overlap
  norm_cast
  have a := Submodule.finrank_sup_add_finrank_inf_eq (F j) (G j)
  have b := Submodule.finrank_le (F j ⊔ G j)
  omega


variable {U : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
variable {W : Type*} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

def combine (F : Chain V) (G : Chain U) : Chain (V × U) := fun j => (F j).prod (G j)

theorem split (A B : S) (C D : Submodule ℚ U) :
    overlap (A.prod C) (B.prod D) = overlap A B + overlap C D := by
  have aux (R : S) (T : Submodule ℚ U) :
      finrank ℚ (R.prod T) = finrank ℚ R + finrank ℚ T := by
    let e : (R.prod T) ≃ₗ[ℚ] R × T :=
      { toFun := fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
        invFun := fun y => ⟨(y.1.val,y.2.val),y.1.property,y.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq,finrank_prod]
  unfold overlap
  rw [Submodule.prod_inf_prod,aux,Nat.cast_add]

theorem cost_add (F G : Chain V) (H I : Chain U) :
    cost (combine F H) (combine G I) = cost F G + cost H I := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [cell,combine,split]
  ring

theorem numerator (Z : Chain W) (F G : Chain V) (H I : Chain U)
    (j : Fin 3) (m : ℕ) (h : ∀ i, i ≠ j → F i = G i)
    (hs : (finrank ℚ (F j) ≤ m ∧ finrank ℚ (G j) ≤ m) ∨
      (finrank ℚ V ≤ finrank ℚ (F j) + m ∧ finrank ℚ V ≤ finrank ℚ (G j) + m)) :
    cost (combine Z (combine F H)) (combine Z (combine G I)) ≤ 2 * m + 9 * finrank ℚ U := by
  rw [cost_add,cost_add,empty,zero_add]
  exact add_le_add (singleton _ _ _ _ h hs) (tail H I)

#print axioms tail
#print axioms empty
#print axioms one
#print axioms singleton
#print axioms cost_add
#print axioms numerator
end
end Graviterra.RareRanks
