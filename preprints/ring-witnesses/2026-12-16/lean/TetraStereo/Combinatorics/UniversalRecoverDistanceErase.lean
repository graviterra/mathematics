import TetraStereo.Combinatorics.UniversalRecoverSparse
import TetraStereo.Combinatorics.UniversalRecoverDistanceWord

/-!
# Errors and identified erasures of registered orientation readings

Both explanations of a report use the same known set of missing sites.
An erasure may occur anywhere, but it hides no more than one disagreement.
An unflagged substitution can instead be charged to either explanation.
-/
namespace TetraStereo.Combinatorics.Universal.Recover
open Finset

variable {n p q : ℕ}

section General
variable {α : Type*} [DecidableEq α]

def mismatchOn (A : Finset α) (x y : α → Bool) : ℕ :=
  (A.filter fun i => x i ≠ y i).card

/-- Includes any fixed erasure pattern by taking A to be the surviving sites. -/
theorem fixed_erasures (A : Finset α) (x y : α → Bool) (e f : ℕ) :
    (∃ z, mismatchOn A x z ≤ e ∧ mismatchOn A y z ≤ f) ↔ mismatchOn A x y ≤ e+f := by
  constructor
  · rintro ⟨z,a,b⟩
    refine le_trans ?_ (Nat.add_le_add a b)
    unfold mismatchOn
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro i hi
    obtain ⟨l,r⟩ := mem_filter.mp hi
    by_cases h : x i = z i
    · exact mem_union_right _ (mem_filter.mpr ⟨l,fun g => r (h.trans g.symm)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨l,h⟩)
  intro h
  let s := A.filter fun i => x i ≠ y i
  change s.card ≤ e+f at h
  obtain ⟨t,sub,size⟩ := exists_subset_card_eq (min_le_right e s.card)
  let z := fun i => if i ∈ t then y i else x i
  have left : A.filter (fun i => x i ≠ z i) = t := by
    ext i
    by_cases a : i ∈ t
    · have b := mem_filter.mp (sub a)
      simp [z,b.1,b.2,a]
    simp [z,a]
  have right : A.filter (fun i => y i ≠ z i) = s \ t := by
    ext i
    by_cases a : i ∈ t <;> simp [s,z,a,ne_comm]
  refine ⟨z,?_,?_⟩
  · rw [mismatchOn,left,size]
    exact min_le_left _ _
  rw [mismatchOn,right,card_sdiff_of_subset sub,size]
  omega

def MaskedOn (A : Finset α) (e f s : ℕ) (x y : α → Bool) : Prop :=
  ∃ S ⊆ A, S.card ≤ s ∧ ∃ z, mismatchOn (A \ S) x z ≤ e ∧ mismatchOn (A \ S) y z ≤ f

theorem masked_on_iff (A : Finset α) (e f s : ℕ) (x y : α → Bool) :
    MaskedOn A e f s x y ↔ mismatchOn A x y ≤ e+f+s := by
  let diff := A.filter fun i => x i ≠ y i
  have eq (S : Finset α) : mismatchOn (A \ S) x y = (diff \ S).card := by
    unfold mismatchOn
    congr 1
    ext i
    simp [diff,and_assoc,and_comm]
  change _ ↔ diff.card ≤ _
  constructor
  · rintro ⟨S,_,size,a⟩
    have b := (fixed_erasures (A \ S) x y e f).mp a
    rw [eq] at b
    have h := (le_card_sdiff S diff).trans b
    omega
  intro h
  obtain ⟨S,sub,c⟩ := exists_subset_card_eq (min_le_right s diff.card)
  refine ⟨S,Subset.trans sub (filter_subset _ _),c.le.trans (min_le_left _ _),
    (fixed_erasures (A \ S) x y e f).mpr ?_⟩
  rw [eq,card_sdiff_of_subset sub,c]
  omega

end General

namespace Sparse
variable {m : ℕ}

/-- No two varying block words can explain one report with at most s
identified missing readings and e, f unflagged errors respectively.
An index is a reading, so repeated visits count separately. -/
def DecodesWithin (e f s : ℕ) (L : Fin m → Fin p) (R : Fin m → Fin q) : Prop :=
  ∀ (u : Fin p → Bool) (v : Fin q → Bool),
    (∃ i j, u i ≠ u j) → (∃ i j, v i ≠ v j) →
      ¬ MaskedOn univ e f s (u ∘ L) (v ∘ R)

def Decodes (e s : ℕ) (L : Fin m → Fin p) (R : Fin m → Fin q) :=
  DecodesWithin e e s L R

theorem decodesWithin_iff (e f s : ℕ) (L : Fin m → Fin p) (R : Fin m → Fin q) :
    DecodesWithin e f s L R ↔ Separates (e+f+s+1) L R := by
  unfold DecodesWithin Separates
  simp only [masked_on_iff,mismatchOn,Function.comp_apply,not_le,Nat.succ_le_iff]

theorem decodes_iff (e s : ℕ) (L : Fin m → Fin p) (R : Fin m → Fin q) :
    Decodes e s L R ↔ Separates (2*e+s+1) L R := by
  rw [Decodes,decodesWithin_iff,Nat.two_mul]

end Sparse

abbrev MaskedOverlap (n e f s : ℕ) (x y : ℕ → Bool) := MaskedOn (range n) e f s x y

theorem masked_overlap_iff (n e f s : ℕ) (x y : ℕ → Bool) :
    MaskedOverlap n e f s x y ↔ mismatch n x y ≤ e+f+s :=
  masked_on_iff (range n) e f s x y

/-- Uniform over all placements of the missing sites, with no distribution
assumptions on the reported bits. -/
theorem TopPair.period_erasure (top : TopPair n p q) (e f s : ℕ) :
    (∃ i j x y, i ≠ j ∧ PrimeWord n i x ∧ PrimeWord n j y ∧ MaskedOverlap n e f s x y) ↔
      gap n p q ≤ e+f+s := by
  rw [← top.ambiguity (e+f) s]
  constructor
  · rintro ⟨i,j,x,y,ne,hx,hy,a⟩
    obtain ⟨z,b,c⟩ := (overlap_iff x y n (e+f) s).mpr ((masked_overlap_iff n e f s x y).mp a)
    exact ⟨i,j,x,y,z,ne,hx,hy,b,c⟩
  rintro ⟨i,j,x,y,z,ne,hx,hy,b,c⟩
  exact ⟨i,j,x,y,ne,hx,hy,(masked_overlap_iff n e f s x y).mpr
    ((overlap_iff x y n (e+f) s).mp ⟨z,b,c⟩)⟩

theorem TopPair.word_erasure (top : TopPair n p q) (e f s : ℕ) :
    (∃ i j x y, x ≠ y ∧ PrimeWord n i x ∧ PrimeWord n j y ∧ MaskedOverlap n e f s x y) ↔
      n/q ≤ e+f+s := by
  rw [← top.word_ambiguity (e+f) s]
  constructor
  · rintro ⟨i,j,x,y,ne,hx,hy,a⟩
    obtain ⟨z,b,c⟩ := (overlap_iff x y n (e+f) s).mpr ((masked_overlap_iff n e f s x y).mp a)
    exact ⟨i,j,x,y,z,ne,hx,hy,b,c⟩
  rintro ⟨i,j,x,y,z,ne,hx,hy,b,c⟩
  exact ⟨i,j,x,y,ne,hx,hy,(masked_overlap_iff n e f s x y).mpr
    ((overlap_iff x y n (e+f) s).mp ⟨z,b,c⟩)⟩

theorem erase_210 (e s : ℕ) :
    (¬ ∃ i j x y, i ≠ j ∧ PrimeWord 210 i x ∧ PrimeWord 210 j y ∧ MaskedOverlap 210 e e s x y)
      ↔ 2*e+s < 60 := by
  rw [top_210.period_erasure,show gap 210 5 7 = 60 by decide]
  omega

theorem erase_word_210 (e s : ℕ) :
    (¬ ∃ i j x y, x ≠ y ∧ PrimeWord 210 i x ∧ PrimeWord 210 j y ∧ MaskedOverlap 210 e e s x y)
      ↔ 2*e+s < 30 := by
  rw [top_210.word_erasure]
  omega

assert_kernel_only fixed_erasures
assert_kernel_only masked_on_iff
assert_kernel_only Sparse.decodesWithin_iff
assert_kernel_only Sparse.decodes_iff
assert_kernel_only masked_overlap_iff
assert_kernel_only TopPair.period_erasure
assert_kernel_only TopPair.word_erasure
assert_kernel_only erase_210
assert_kernel_only erase_word_210
end TetraStereo.Combinatorics.Universal.Recover
