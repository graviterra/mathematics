import TetraStereo.ZakharovLower

/-!
# Products of weakly admissible configurations

The witnesses multiply at any modulus. Taking a product with two
consecutive layers yields the doubling inequality at each prime.
-/

namespace Zakharov
open Finset

variable {p d e n m : ℕ}

theorem product_sizes (h : n ∈ wSizes p d) (g : m ∈ wSizes p e) :
    n * m ∈ wSizes p (d+e) := by
  obtain ⟨X,hX⟩ := h
  obtain ⟨Y,hY⟩ := g
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (n*m)) ≤ Fintype.card (Fin n × Fin m) by simp)
  refine ⟨fun i => Fin.append (X (f i).1) (Y (f i).2), ?_⟩
  intro a ha i j
  apply f.injective
  apply Prod.ext
  · apply hX (fun k => (f (a k)).1) _ i j
    funext t
    simpa only [sum_apply,Pi.zero_apply,Fin.append_left] using congrFun ha (Fin.castAdd e t)
  · apply hY (fun k => (f (a k)).2) _ i j
    funext t
    simpa only [sum_apply,Pi.zero_apply,Fin.append_right] using congrFun ha (Fin.natAdd d t)

theorem binary_size (p : ℕ) : 2 ∈ wSizes p 1 := by
  refine ⟨fun i _ => (i.val : ZMod p), ?_⟩
  intro a ha i j
  have div : p ∣ ∑ k, (a k).val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_sum,sum_apply,Pi.zero_apply] using congrFun ha 0
  by_contra ne
  obtain ⟨s,hs,t,ht⟩ : ∃ s, (a s).val = 0 ∧ ∃ t, (a t).val = 1 := by
    by_cases hi : (a i).val = 0
    · exact ⟨i,hi,j,by omega⟩
    · exact ⟨j,by omega,i,by omega⟩
  have pos : 0 < ∑ k, (a k).val :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨t,mem_univ _,by omega⟩
  have lt : ∑ k, (a k).val < ∑ _ : Fin p, 1 :=
    sum_lt_sum (fun k _ => by omega) ⟨s,mem_univ _,by omega⟩
  exact (Nat.le_of_dvd pos div).not_gt (by simpa using lt)

theorem double_weak {p : ℕ} [Fact p.Prime] (d : ℕ) : 2 * weak p d ≤ weak p (d+1) := by
  rw [mul_comm]
  exact le_csSup (wBounded Fact.out (d+1)) (product_sizes (weakAttained Fact.out d) (binary_size p))

assert_kernel_only product_sizes
assert_kernel_only binary_size
assert_kernel_only double_weak
end Zakharov
