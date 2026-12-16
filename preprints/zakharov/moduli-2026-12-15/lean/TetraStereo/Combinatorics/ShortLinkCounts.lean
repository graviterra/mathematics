import TetraStereo.Combinatorics.ShortKernelFive

/-!
# Replacing a zero-sum list by its multiplicities

The length is positive, with no primality assumption. Labels of weight
zero contribute no members to the dependent sum used to expand the list.
-/
namespace Zakharov.Link
open Finset EmptySimplexPacking

def Constant {r : ℕ} (w : Fin r → ℕ) (n : ℕ) : Prop := ∃ i, w i = n

theorem counts_iff {r d n : ℕ} (hn : 0 < n) (X : Fin r → Fin d → ZMod n) :
    Hollow n X ↔ ∀ w : Fin r → ℕ, (∑ i, w i) = n →
      (∑ i, w i • X i) = 0 → Constant w n := by
  constructor
  · intro h w hw hz
    have hc : Fintype.card (Fin n) = Fintype.card (Σ i, Fin (w i)) := by
      simp [Fintype.card_sigma,hw]
    let e := Fintype.equivOfCardEq hc
    have ha : ∑ k : Fin n, X (e k).1 = 0 := by
      calc
        _ = ∑ y : (Σ i, Fin (w i)), X y.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = _ := by simpa [Fintype.sum_sigma] using hz
    let i := (e ⟨0,hn⟩).1
    refine ⟨i,?_⟩
    apply Eq.trans _ hw
    symm
    apply sum_eq_single_of_mem i (mem_univ _)
    intro j _ hj
    by_contra ne
    apply hj
    have eq := h (fun k => (e k).1) ha (e.symm ⟨j,⟨0,Nat.pos_of_ne_zero ne⟩⟩) ⟨0,hn⟩
    simpa [i] using eq
  · intro h a ha
    let w (i : Fin r) := #(univ.filter fun k => a k = i)
    have hw : ∑ i, w i = n := by
      calc
        _ = ∑ i, ∑ k, if a k = i then 1 else (0:ℕ) := by simp [w]
        _ = n := by rw [sum_comm]; simp
    have hz : ∑ i, w i • X i = 0 := by
      calc
        _ = ∑ i, ∑ k, if a k = i then X i else 0 := by
          apply sum_congr rfl
          intro i _
          rw [← sum_filter,sum_const]
        _ = ∑ k, X (a k) := by rw [sum_comm]; simp
        _ = 0 := ha
    obtain ⟨i,hi⟩ := h w hw hz
    have full : (univ.filter fun k => a k = i) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; exact hi.ge)
    have eq (k) : a k = i := (mem_filter.mp (show k ∈ univ.filter fun k => a k = i by
      rw [full]; exact mem_univ _)).2
    exact fun j k => (eq j).trans (eq k).symm

assert_kernel_only counts_iff
#print axioms Zakharov.Link.counts_iff
end Zakharov.Link
