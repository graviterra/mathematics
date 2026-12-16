import TetraStereo.Combinatorics.ShortLinkClass
import TetraStereo.Combinatorics.ShortLinkEventually

/-!
# All six labels are essential

At odd length, a nonconstant zero sum without full support can only
have length divisible by nine. Taking lengths congruent to one modulo
eighteen proves intrinsic admissibility of every proper subconfiguration.
-/
namespace Zakharov.Link
open EmptySimplexPacking Finset

theorem support {n : ℕ} (ho : Odd n) (hn : ¬ 9 ∣ n) (w : Fin 6 → ℕ)
    (h : ∑ i, w i = n) (z : ∑ i, w i • reduce n points i = 0) :
    Constant w n ∨ ∀ i, 0 < w i := by
  have e := (zero_iff w).mp z
  simp only [sums] at e
  have t := (total w).symm.trans h
  rcases extreme ho t (e 0) (e 1) (e 2) (e 3) with one|⟨a,b,c,d⟩
  · left
    rcases one with r|r|r|r|r|r
    · exact ⟨0,r⟩
    · exact ⟨1,r⟩
    · exact ⟨2,r⟩
    · exact ⟨3,r⟩
    · exact ⟨4,r⟩
    · exact ⟨5,r⟩
  · right
    obtain ⟨k,hk⟩ := ho
    have eq : n = 9 * w 0 + 10 * w 3 := by omega
    have ha : 0 < w 0 := by omega
    have hd : 0 < w 3 := by omega
    intro i
    fin_cases i
    · exact ha
    · change 0 < w 1; omega
    · change 0 < w 2; omega
    · exact hd
    · change 0 < w 4; omega
    · change 0 < w 5; omega

theorem proper_hollow {r n : ℕ} (f : Fin r ↪ Fin 6) (hr : r < 6)
    (ho : Odd n) (hn : ¬ 9 ∣ n) :
    Hollow n (reduce n (points ∘ f)) := by
  intro a ha
  let w (i : Fin 6) := #(univ.filter fun k => f (a k) = i)
  have hw : ∑ i, w i = n := by
    calc
      _ = ∑ i, ∑ k, if f (a k) = i then 1 else (0:ℕ) := by simp [w]
      _ = n := by rw [sum_comm]; simp
  have hz : ∑ i, w i • reduce n points i = 0 := by
    calc
      _ = ∑ i, ∑ k, if f (a k) = i then reduce n points i else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter,sum_const]
      _ = ∑ k, reduce n points (f (a k)) := by rw [sum_comm]; simp
      _ = 0 := ha
  rcases support ho hn w hw hz with ⟨i,hi⟩|all
  · have full : (univ.filter fun k => f (a k) = i) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin]; exact hi.ge)
    have eq (k) : f (a k) = i :=
      (mem_filter.mp (show k ∈ univ.filter fun k => f (a k) = i by
        rw [full]; exact mem_univ _)).2
    exact fun j k => f.injective ((eq j).trans (eq k).symm)
  · have surj : Function.Surjective f := by
      intro i
      obtain ⟨k,hk⟩ := card_pos.mp (all i)
      exact ⟨a k,(mem_filter.mp hk).2⟩
    have le := Fintype.card_le_of_surjective _ surj
    rw [Fintype.card_fin,Fintype.card_fin] at le
    exact (hr.not_ge le).elim

theorem proper {r : ℕ} (f : Fin r ↪ Fin 6) (hr : r < 6) :
    UnitConfig (points ∘ f) := by
  apply unit_recurs
  intro M
  exact ⟨18*M+1,by omega,proper_hollow f hr ⟨9*M,by omega⟩ (by omega)⟩

assert_kernel_only support
assert_kernel_only proper_hollow
assert_kernel_only proper
end Zakharov.Link
