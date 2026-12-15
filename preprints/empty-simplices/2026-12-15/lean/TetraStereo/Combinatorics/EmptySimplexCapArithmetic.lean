import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TetraStereo.KernelOnly

/-!
# Averaging four- and five-fold blocks in a 27-position cap construction

An assignment marks ten positions for five-fold blocks and leaves seventeen
for four-fold blocks. The ambient dimension is 6(10·5 + 17·4) = 708. On a row
with z zero positions, j of them marked, the assumed contribution is
112^(118-z) · 12^z · 5^j · 4^(z-j).

The results below concern the count arithmetic. Admissibility of external
rows and validity of the underlying cap construction are separate inputs.
-/
namespace EmptySimplexCapArithmetic
open Finset

abbrev Positions := Finset (Fin 27)
def choices : Finset Positions := powersetCard 10 univ

def rowSize (Z T : Positions) : ℕ :=
  112^(118-Z.card) * 12^Z.card * (5^(T ∩ Z).card * 4^(Z.card-(T ∩ Z).card))

/-- The sum of this row's contributions over all assignments. -/
def rowTotal (z : ℕ) : ℕ :=
  112^(118-z) * 12^z *
    ∑ j ∈ range 11, z.choose j * (27-z).choose (10-j) * (5^j * 4^(z-j))

/-- The inputs are expanded row counts at weights 18, 19 and 20 respectively. -/
def combined (c18 c19 c20 : ℕ) : ℕ :=
  c18 * rowTotal 9 + c19 * rowTotal 8 + c20 * rowTotal 7

theorem assignments : (27 : ℕ).choose 10 = 8436285 := by
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

theorem totals :
    rowTotal 9 = 112^109 * 12^9 * 4825383747102 ∧
    rowTotal 8 = 112^110 * 12^8 * 1108218121963 ∧
    rowTotal 7 = 112^111 * 12^7 * 254401609904 := by
  unfold rowTotal
  rw [Nat.choose_eq_fast_choose]
  decide +kernel

theorem mixed :
    (27 : ℕ).choose 10 * 22203999452^708 <
      combined 28 1280424 42 * (10^10)^708 := by
  unfold combined
  rw [assignments, totals.1, totals.2.1, totals.2.2]
  decide +kernel

theorem x_evolve :
    (27 : ℕ).choose 10 * 22203761872^708 <
      combined 0 1270863 0 * (10^10)^708 := by
  unfold combined
  rw [assignments, totals.1, totals.2.1, totals.2.2]
  decide +kernel

theorem smaller_input :
    (27 : ℕ).choose 10 * 22203757429^708 <
      combined 0 1270683 0 * (10^10)^708 := by
  unfold combined
  rw [assignments, totals.1, totals.2.1, totals.2.2]
  decide +kernel

assert_kernel_only assignments
assert_kernel_only totals
assert_kernel_only mixed
assert_kernel_only x_evolve
assert_kernel_only smaller_input


theorem intersection_count (Z : Positions) {j : ℕ} (hj : j ∈ range 11) :
    (choices.filter fun T ↦ (T ∩ Z).card = j).card =
      Z.card.choose j * (27-Z.card).choose (10-j) := by
  have h0 := mem_range.mp hj
  have he : (univ \ Z).card = 27 - Z.card := by
    rw [card_sdiff_of_subset (subset_univ Z), card_univ, Fintype.card_fin]
  rw [← he, ← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_bij (fun T _ ↦ (T ∩ Z, T \ Z))
  · intro T hT
    obtain ⟨hT,hj⟩ := mem_filter.mp hT
    have hc := (mem_powersetCard.mp hT).2
    have hd := card_sdiff_add_card_inter T Z
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hj⟩,
      mem_powersetCard.mpr ⟨fun _ h ↦ mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩,
        by change (T \ Z).card = 10 - j; omega⟩⟩
  · intro T _ U _ heq
    have ha : T ∩ Z = U ∩ Z := congrArg Prod.fst heq
    have hb : T \ Z = U \ Z := congrArg Prod.snd heq
    rw [← sdiff_union_inter T Z, ha, hb, sdiff_union_inter]
  · rintro ⟨A,B⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ha,hac⟩ := mem_powersetCard.mp ha
    obtain ⟨hb,hbc⟩ := mem_powersetCard.mp hb
    have hz (x) (hx : x ∈ B) : x ∉ Z := (mem_sdiff.mp (hb hx)).2
    have hd : Disjoint A B := disjoint_left.mpr (fun x hxa hxb ↦ hz x hxb (ha hxa))
    have h1 : (A ∪ B) ∩ Z = A := by
      ext x
      simp only [mem_inter, mem_union]
      exact ⟨fun ⟨h,hz'⟩ ↦ h.resolve_right (fun h' ↦ hz _ h' hz'),
        fun h ↦ ⟨Or.inl h,ha h⟩⟩
    have h2 : (A ∪ B) \ Z = B := by
      ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨h,hz'⟩ ↦ h.resolve_left (fun h' ↦ hz' (ha h')),
        fun h ↦ ⟨Or.inr h,hz x h⟩⟩
    have hcard : (A ∪ B).card = 10 := by
      rw [card_union_of_disjoint hd]
      change A.card = j at hac
      change B.card = 10-j at hbc
      omega
    exact ⟨A ∪ B, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hcard⟩,(congrArg Finset.card h1).trans hac⟩,
      Prod.ext h1 h2⟩

theorem row_average (Z : Positions) :
    ∑ T ∈ choices, rowSize Z T = rowTotal Z.card := by
  have hr (T) (hT : T ∈ choices) : (T ∩ Z).card ∈ range 11 := by
    have hc := (mem_powersetCard.mp hT).2
    have := card_le_card (show T ∩ Z ⊆ T from inter_subset_left)
    exact mem_range.mpr (by omega)
  unfold rowSize rowTotal
  rw [← mul_sum, ← sum_fiberwise_of_maps_to' hr
    (fun j ↦ 5^j * 4^(Z.card-j))]
  refine congrArg (fun n : ℕ ↦ 112^(118-Z.card)*12^Z.card * n) ?_
  exact sum_congr rfl fun j hj ↦ by
    rw [sum_const, Nat.nsmul_eq_mul, intersection_count Z hj]

variable {ι : Type*}

/-- Contributions are counted per indexed row, allowing different rows to
share the same number of zeros. Their positions need no symmetry. -/
theorem total_average (S : Finset ι) (Z : ι → Positions)
    (h : ∀ i ∈ S, (Z i).card ∈ ({9,8,7} : Finset ℕ)) :
    (∑ T ∈ choices, ∑ i ∈ S, rowSize (Z i) T) =
      combined (S.filter fun i ↦ (Z i).card = 9).card
        (S.filter fun i ↦ (Z i).card = 8).card (S.filter fun i ↦ (Z i).card = 7).card := by
  rw [sum_comm]
  simp_rw [row_average]
  rw [← sum_fiberwise_of_maps_to' h rowTotal]
  simp only [sum_const, Nat.nsmul_eq_mul, sum_insert (show (9 : ℕ) ∉ ({8,7} : Finset ℕ) by decide),
    sum_insert (show (8 : ℕ) ∉ ({7} : Finset ℕ) by decide), sum_singleton, combined, add_assoc]

/-- With the given support counts, some choice beats the specified threshold.
The hypothesis on capSize isolates the geometric part of the construction. -/
theorem exists_assignment (S : Finset ι) (Z : ι → Positions) (capSize : Positions → ℕ)
    (h : ∀ i ∈ S, (Z i).card ∈ ({9,8,7} : Finset ℕ))
    (hsize : ∀ T ∈ choices, (∑ i ∈ S, rowSize (Z i) T) ≤ capSize T)
    (b : ℕ)
    (bound : (27 : ℕ).choose 10 * b^708 <
      combined (S.filter fun i ↦ (Z i).card = 9).card
        (S.filter fun i ↦ (Z i).card = 8).card (S.filter fun i ↦ (Z i).card = 7).card *
          (10^10)^708) :
    ∃ T ∈ choices, b^708 < capSize T * (10^10)^708 := by
  rw [← total_average S Z h, sum_mul] at bound
  by_contra! hf
  have hle (T) (ht : T ∈ choices) :
      (∑ i ∈ S, rowSize (Z i) T) * (10^10)^708 ≤ b^708 :=
    (Nat.mul_le_mul_right _ (hsize T ht)).trans (hf T ht)
  have hs := sum_le_sum hle
  rw [sum_const, Nat.nsmul_eq_mul, choices, card_powersetCard, card_univ, Fintype.card_fin] at hs
  exact (not_lt_of_ge hs) bound

assert_kernel_only intersection_count
assert_kernel_only row_average
assert_kernel_only total_average
assert_kernel_only exists_assignment


/-- An expanded row family with the stated histogram and a certified lower
bound on the size obtained for each individual assignment. -/
structure Inputs (S : Finset ι) (Z : ι → Positions) (capSize : Positions → ℕ)
    (c18 c19 c20 : ℕ) : Prop where
  weights : ∀ i ∈ S, (Z i).card ∈ ({9,8,7} : Finset ℕ)
  at18 : (S.filter fun i ↦ (Z i).card = 9).card = c18
  at19 : (S.filter fun i ↦ (Z i).card = 8).card = c19
  at20 : (S.filter fun i ↦ (Z i).card = 7).card = c20
  size : ∀ T ∈ choices, (∑ i ∈ S, rowSize (Z i) T) ≤ capSize T

variable {S : Finset ι} {Z : ι → Positions} {capSize : Positions → ℕ}

theorem exists_mixed (h : Inputs S Z capSize 28 1280424 42) :
    ∃ T ∈ choices, 22203999452^708 < capSize T * (10^10)^708 := by
  apply exists_assignment S Z capSize h.weights h.size
  rw [h.at18, h.at19, h.at20]
  exact mixed

theorem exists_x_evolve (h : Inputs S Z capSize 0 1270863 0) :
    ∃ T ∈ choices, 22203761872^708 < capSize T * (10^10)^708 := by
  apply exists_assignment S Z capSize h.weights h.size
  rw [h.at18, h.at19, h.at20]
  exact x_evolve

assert_kernel_only exists_mixed
assert_kernel_only exists_x_evolve

end EmptySimplexCapArithmetic
