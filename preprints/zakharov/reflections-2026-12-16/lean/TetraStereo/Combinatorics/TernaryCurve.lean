import TetraStereo.Combinatorics.TernaryLocalCover

/-! # Sign flips on a rational normal curve

The indices are 0,...,n and the gaps have indices 0,...,n-1.
A sign list for an affine chart of degree d has at most d changes.
This file proves the combinatorial part of the exposure criterion
uniformly in the degree. It does not assume an ordering of old vs new sites.
-/
namespace Zakharov.Curve
open Finset

def gaps (n : ℕ) (b : ℕ → Bool) : Finset ℕ :=
  (range n).filter fun i => b i ≠ b (i+1)

def flipAt (b : ℕ → Bool) (x i : ℕ) : Bool :=
  if i = x then !(b i) else b i

def ends (E : Finset ℕ) := E ∪ E.image Nat.succ

theorem ends_size (E : Finset ℕ) : (ends E).card ≤ 2 * E.card := by
  have h : (E.image Nat.succ).card ≤ E.card := card_image_le
  unfold ends
  have := card_union_le E (E.image Nat.succ)
  omega

variable {n d x : ℕ} {b : ℕ → Bool}

theorem flip_upper : (gaps n (flipAt b x)).card ≤ (gaps n b).card + 2 := by
  have h : gaps n (flipAt b x) ⊆ insert (x-1) (insert x (gaps n b)) := by
    intro i hi
    obtain ⟨hr,hb⟩ := mem_filter.mp hi
    by_cases p : i + 1 = x
    · exact mem_insert.mpr (.inl (by omega))
    by_cases q : i = x
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl q)))
    simp only [flipAt, if_neg q, if_neg p] at hb
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_filter.mpr ⟨hr,hb⟩))))
  have := card_le_card h
  have := card_insert_le (x-1) (insert x (gaps n b))
  have := card_insert_le x (gaps n b)
  omega

theorem flip_lower (hx : x ≤ n) (free : x ∉ ends (gaps n b)) :
    (gaps n b).card + (if x = 0 then 0 else 1) + (if x = n then 0 else 1)
      ≤ (gaps n (flipAt b x)).card := by
  let E := gaps n b
  let F := gaps n (flipAt b x)
  have r : x ∉ E := fun h => free (mem_union.mpr (.inl h))
  have l (i : ℕ) (eq : i+1=x) : i ∉ E :=
    fun h => free (mem_union.mpr (.inr (mem_image.mpr ⟨i,h,eq⟩)))
  have sub : E ⊆ F := by
    intro i hi
    have a : i ≠ x := fun eq => r (eq ▸ hi)
    have c : i+1 ≠ x := fun eq => l i eq hi
    obtain ⟨hr,hb⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    exact ⟨hr,by simpa only [flipAt, if_neg a, if_neg c] using hb⟩
  have left (p : x ≠ 0) : x-1 ∈ F := by
    have i : x-1+1=x := by omega
    have k : x-1 ∈ range n := mem_range.mpr (by omega)
    have e : b (x-1) = b x := by
      by_contra neq
      exact l _ i (mem_filter.mpr ⟨k,by rwa [i]⟩)
    apply mem_filter.mpr
    refine ⟨k,?_⟩
    have ne : x-1 ≠ x := by omega
    simp [flipAt,ne,i,e]
  have right (p : x ≠ n) : x ∈ F := by
    have k : x ∈ range n := mem_range.mpr (by omega)
    have e : b x = b (x+1) := by
      by_contra neq
      exact r (mem_filter.mpr ⟨k,neq⟩)
    apply mem_filter.mpr
    refine ⟨k,?_⟩
    simp [flipAt,e]
  change E.card + _ + _ ≤ F.card
  by_cases a : x = 0
  · by_cases c : x = n
    · simpa [a,c,← c] using card_le_card sub
    have h := card_le_card (insert_subset (right c) sub)
    rw [card_insert_of_notMem r] at h
    simpa [if_pos a,if_neg c] using h
  have j := l (x-1) (by omega)
  have sj := insert_subset (left a) sub
  by_cases c : x = n
  · have h := card_le_card sj
    rw [card_insert_of_notMem j] at h
    simp only [if_neg a,if_pos c,Nat.add_zero]
    exact h
  have h := card_le_card (insert_subset (right c) sj)
  have t : x ∉ insert (x-1) E := by
    simp only [mem_insert,not_or]
    exact ⟨by omega,r⟩
  rw [card_insert_of_notMem t,card_insert_of_notMem j] at h
  simp only [if_neg a,if_neg c]
  exact h

/-- If even one position fails, at most twice the degree can pass. -/
theorem few_exposed (h : (gaps n b).card ≤ d) (bad : d < (gaps n (flipAt b x)).card)
    {S : Finset ℕ} (pos : ∀ i ∈ S, i ≤ n)
    (good : ∀ i ∈ S, (gaps n (flipAt b i)).card ≤ d) : S.card ≤ 2*d := by
  let E := gaps n b
  have u := flip_upper (n := n) (b := b) (x := x)
  have cap := ends_size E
  change E.card ≤ d at h
  change _ ≤ E.card + 2 at u
  by_cases eq : E.card = d
  · by_cases z : n = 0
    · subst n
      simp [gaps] at bad
    have sub : S ⊆ ends E := by
      intro i hi
      by_contra neg
      have t := flip_lower (b := b) (pos i hi) neg
      have v := good i hi
      change E.card + _ + _ ≤ _ at t
      split_ifs at t <;> omega
    exact (card_le_card sub).trans (by omega)
  have sub : S ⊆ insert 0 (insert n (ends E)) := by
    intro i hi
    by_contra neg
    simp only [mem_insert,not_or] at neg
    have t := flip_lower (b := b) (pos i hi) neg.2.2
    have v := good i hi
    change E.card + _ + _ ≤ _ at t
    rw [if_neg neg.1,if_neg neg.2.1] at t
    omega
  have := card_le_card sub
  have := card_insert_le 0 (insert n (ends E))
  have := card_insert_le n (ends E)
  omega

theorem all_exposed (h : (gaps n b).card ≤ 4) {S : Finset ℕ} (many : 9 ≤ S.card)
    (pos : ∀ i ∈ S, i ≤ n) (good : ∀ i ∈ S, (gaps n (flipAt b i)).card ≤ 4)
    (j : ℕ) : (gaps n (flipAt b j)).card ≤ 4 := by
  by_contra! bad
  have := few_exposed h bad pos good
  omega

assert_kernel_only ends_size
assert_kernel_only flip_upper
assert_kernel_only flip_lower
assert_kernel_only few_exposed
assert_kernel_only all_exposed
#print axioms Zakharov.Curve.few_exposed
#print axioms Zakharov.Curve.all_exposed

end Zakharov.Curve
