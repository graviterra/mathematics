import TetraStereo.Combinatorics.EmptySimplexFiveLine
import TetraStereo.Combinatorics.EmptySimplexFiveBudget
import TetraStereo.Combinatorics.EmptySimplexSeven
import TetraStereo.Combinatorics.EmptySimplexRigidityEleven

/-! # Equality at the odd prime threshold, including every small prime -/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
open scoped Classical
local instance instEmptySimplexEqualityPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instEmptySimplexEqualityPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instEmptySimplexEqualityPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

variable {p n : ℕ}

private theorem four_gaps (G : Fin n → Point 5) (d : Dir 5) :
    U G d = 6*(gap G d 1 + gap G d 2) := by
  have h : (univ.erase 0 : Finset (ZMod 5)) = {1,-1,2,-2} := by decide +kernel
  rw [U,h,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_singleton,gap_neg,gap_neg]
  ring

theorem five_rigidity_exact (G : Fin n → Point 5) (hn : n = 15) (H : Tall G 6) :
    Standard G ∨ (Exceptional G ∧ ∀ d, (bundle G d).card = 0 → U G d = 1200) := by
  rcases five_budget G hn H with h|⟨d,hd,hu,hc⟩|⟨d,hd,hm,hc,hu,hp⟩
  · exact Or.inl h
  · have h1 := U_zero_gap hn H hu (show (1 : ZMod 5) ≠ 0 by decide)
    have h2 := U_zero_gap hn H hu (show (2 : ZMod 5) ≠ 0 by decide)
    rcases five_not_both hn H d (by omega) (by omega) with h|h
    · exact (h h1).elim
    · exact (h h2).elim
  · have h1 := gap_empty hn H hd (show (1 : ZMod 5) ≠ 0 by decide)
    have h2 := gap_empty hn H hd (show (2 : ZMod 5) ≠ 0 by decide)
    norm_num at h1 h2
    have h3 := five_not_both hn H d (by omega) (by omega)
    have he := four_gaps G d
    have ht : U G d = 1200 := by omega
    refine Or.inr ⟨?_,?_⟩
    · rcases show gap G d 1 = 0 ∨ gap G d 2 = 0 by omega with h|h
      · exact exceptional_of_tight hn H hd hm (hp ht.ge) (by decide) h
      · exact exceptional_of_tight hn H hd hm (hp ht.ge) (by decide) h
    · intro e hed
      by_cases h : e = d
      · exact h.symm ▸ ht
      have := hm e h
      omega

theorem five_rigidity (G : Fin n → Point 5) (hn : n = 15) (H : Tall G 6) :
    Standard G ∨ Exceptional G := (five_rigidity_exact G hn H).imp_right And.left

theorem ordinary_form [Fact p.Prime] (G : Fin n → Point p)
    (hn : n = 2*p+5) (H : Tall G (p+1)) (hp : p ≠ 5) : Standard G := by
  by_cases h : p ≤ 3 ∨ 11 < p
  · exact odd_rigidity G hn H h
  have : p = 7 ∨ p = 11 := by
    have hq : p = 4 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 := by omega
    have hprime := (Fact.out : p.Prime)
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | exact absurd hprime (by decide)
  rcases this with rfl|rfl
  · exact seven_rigidity G hn H
  · exact eleven_rigidity G hn H

assert_kernel_only five_rigidity_exact
assert_kernel_only five_rigidity
assert_kernel_only ordinary_form

end EmptySimplexRigidity
