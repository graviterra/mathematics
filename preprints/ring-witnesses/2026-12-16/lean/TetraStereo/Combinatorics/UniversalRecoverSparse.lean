import TetraStereo.KernelOnly
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Reading schedules as bipartite multigraphs -/
namespace TetraStereo.Combinatorics.Universal.Recover.Sparse
open Finset

variable {m p q d : ℕ} {L : Fin m → Fin p} {R : Fin m → Fin q}

/-- One edge per measurement, allowing repeated readings. Index maps give
the two residues compared by a pair of hypotheses. Both words must vary. -/
def Separates (d : ℕ) (L : Fin m → Fin p) (R : Fin m → Fin q) : Prop :=
  ∀ (u : Fin p → Bool) (v : Fin q → Bool),
    (∃ i j, u i ≠ u j) → (∃ i j, v i ≠ v j) →
      d ≤ (univ.filter fun i => u (L i) ≠ v (R i)).card

theorem Separates.symm (h : Separates d L R) : Separates d R L := by
  intro v u b a
  simpa only [ne_comm (a := u _)] using h u v a b

def edges (L : Fin m → Fin p) (A : Finset (Fin p)) :=
  univ.filter fun i => L i ∈ A

def fiber (L : Fin m → Fin p) (i : Fin p) := univ.filter fun x => L x = i

def deg (L : Fin m → Fin p) (i : Fin p) := (fiber L i).card

theorem degree_sum (L : Fin m → Fin p) (A : Finset (Fin p)) :
    ∑ i ∈ A, deg L i = (edges L A).card :=
  sum_card_fiberwise_eq_card_filter univ A L

theorem total (L : Fin m → Fin p) : ∑ i, deg L i = m := by
  simp [degree_sum,edges]

theorem mem_fiber {x i} : x ∈ fiber L i ↔ L x = i := by simp [fiber]

theorem mem_edges {x A} : x ∈ edges L A ↔ L x ∈ A := by simp [edges]

theorem block_sum (L : Fin m → Fin p) (s : Finset (Fin m)) :
    ∑ i, (fiber L i ∩ s).card = s.card := by
  have e (i : Fin p) : fiber L i ∩ s = s.filter fun x => L x = i := by
    ext
    simp [mem_fiber,and_comm]
  simp only [e]
  simpa using sum_card_fiberwise_eq_card_filter s univ L

def Proper (A : Finset (Fin p)) : Prop := A.Nonempty ∧ A ≠ univ

theorem proper_single (hp : 1 < p) (i : Fin p) : Proper {i} := by
  refine ⟨singleton_nonempty i,fun e => ?_⟩
  have h := congrArg Finset.card e
  simp only [card_singleton,card_univ,Fintype.card_fin] at h
  omega

theorem varies {A : Finset (Fin p)} (a : Proper A) :
    ∃ i j : Fin p, decide (i ∈ A) ≠ decide (j ∈ A) := by
  obtain ⟨i,h⟩ := a.1
  obtain ⟨j,_,b⟩ := exists_of_ssubset (show A ⊂ univ from
    ⟨subset_univ _,fun e => a.2 (Subset.antisymm (subset_univ _) e)⟩)
  exact ⟨i,j,by simp [h,b]⟩

/-- Hamming distance equals the cut size, with both sides required to split. -/
theorem cut_eq (L : Fin m → Fin p) (R : Fin m → Fin q)
    (A : Finset (Fin p)) (B : Finset (Fin q)) :
    (univ.filter fun x => decide (L x ∈ A) ≠ decide (R x ∈ B)).card +
      2 * (edges L A ∩ edges R B).card = (edges L A).card + (edges R B).card := by
  have e : (univ.filter fun x => decide (L x ∈ A) ≠ decide (R x ∈ B)) =
      (edges L A ∪ edges R B) \ (edges L A ∩ edges R B) := by
    ext x
    by_cases h : L x ∈ A <;> by_cases g : R x ∈ B <;> simp [mem_edges,h,g]
  have k := card_sdiff_add_card_eq_card (show edges L A ∩ edges R B ⊆ edges L A ∪ edges R B from
    inter_subset_left.trans subset_union_left)
  rw [e,Nat.two_mul,← add_assoc,k,card_union_add_card_inter]

theorem Separates.cut (h : Separates d L R) {A : Finset (Fin p)} {B : Finset (Fin q)}
    (a : Proper A) (b : Proper B) :
    d + 2 * (edges L A ∩ edges R B).card ≤ (edges L A).card + (edges R B).card := by
  rw [← cut_eq]
  exact Nat.add_le_add_right (h _ _ (varies a) (varies b)) _

theorem Separates.pair (h : Separates d L R) (hp : 1 < p) (hq : 1 < q)
    (i : Fin p) (j : Fin q) :
    d + 2 * (fiber L i ∩ fiber R j).card ≤ deg L i + deg R j := by
  simpa [edges,deg,fiber] using h.cut (proper_single hp i) (proper_single hq j)

theorem Separates.incident (h : Separates d L R) (hp : 1 < p) (hq : 1 < q) (x : Fin m) :
    d + 2 ≤ deg L (L x) + deg R (R x) := by
  have k := h.pair hp hq (L x) (R x)
  have l := card_pos.mpr (show (fiber L (L x) ∩ fiber R (R x)).Nonempty from
    ⟨x,mem_inter.mpr ⟨mem_fiber.mpr rfl,mem_fiber.mpr rfl⟩⟩)
  omega

assert_kernel_only Separates.symm
assert_kernel_only degree_sum
assert_kernel_only total
assert_kernel_only block_sum
assert_kernel_only cut_eq
assert_kernel_only Separates.cut
assert_kernel_only Separates.pair
assert_kernel_only Separates.incident
end TetraStereo.Combinatorics.Universal.Recover.Sparse
