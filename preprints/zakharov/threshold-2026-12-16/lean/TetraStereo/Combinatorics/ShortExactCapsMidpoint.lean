import TetraStereo.Combinatorics.ShortExactCapsFrame
import TetraStereo.Combinatorics.ShortDescentCounts

/-!
# Three-site line restrictions in a fixed spatial chart

The hollow array retains its two transverse columns together with
a one-dimensional parameter on the specified subset. When the subset
has nine labels, its parameter sum is divisible by three.
-/
namespace Zakharov.Transport
open Last Cover Family EmptySimplexPacking Ten Finset
open scoped Classical
variable {p n k : ℕ} [Fact p.Prime] {Y : Configuration (Fin n) 3}
    {Z : Fin n → Fin 2 → ZMod p}

theorem line_hollow (hu : Hollow p (Plane.point (reduce p Y) Z))
    (S : Finset (Fin n)) (g : Fin k ≃ ↥S)
    (v : Row (Fin n)) (m z : Ten.Point)
    (param : ∀ i ∈ S, ∀ j, Y i j = m j + (z j - m j) * v i) :
    Hollow p (fun a => (Fin.cons (v (g a).val : ZMod p) (Z (g a).val) : Fin 3 → ZMod p)) := by
  intro a ha s t
  apply g.injective
  apply Subtype.ext
  let i (q) := (g (a q)).val
  apply hu i _ s t
  have hv : ∑ q, (v (i q) : ZMod p) = 0 := by
    simpa [i,sum_apply] using congrFun ha 0
  funext l
  cases l using Fin.addCases (m:=3) (n:=2) with
  | left l =>
    have e (q) := param (i q) (g _).property l
    simp only [Plane.point,reduce,sum_apply,Fin.append_left,Pi.zero_apply,e,
      map_intCast,Int.cast_add,Int.cast_mul,sum_add_distrib,← mul_sum,hv]
    simp [nsmul_eq_mul]
  | right l =>
    simpa [Plane.point,i,sum_apply] using congrFun ha l.succ

set_option exponentiation.threshold 2700 in
theorem midpoint (hp : 2^1048576 < p)
    (hu : Hollow p (Plane.point (reduce p Y) Z)) (a b c : Ten.Point)
    (ne : a ≠ b ∧ a ≠ c ∧ b ≠ c) (mid : ∀ j, a j + c j = 2 * b j) :
    Counts.Side (pop Y a) (pop Y c) (pop Y b) := by
  have cap := Last.three hp
  have div (X : Fin 9 → Fin 3 → ZMod p) := @Last.nine_prime p _ hp X
  clear hp
  let S := univ.filter fun i => Y i = a ∨ Y i = b ∨ Y i = c
  let v : Row (Fin n) := fun i => (if Y i = c then 1 else 0) - (if Y i = a then 1 else 0)
  have length : #S = pop Y a + pop Y b + pop Y c := by
    have eq (i : Fin n) : (if Y i = a ∨ Y i = b ∨ Y i = c then 1 else 0 : ℕ) =
        (if Y i = a then 1 else 0) + (if Y i = b then 1 else 0) + (if Y i = c then 1 else 0) := by
      by_cases ha : Y i = a
      · simp [ha,ne.1,ne.2.1]
      by_cases hm : Y i = b
      · simp [hm,ne.1.symm,ne.2.2]
      simp [ha,hm]
    simpa only [S,pop,sum_add_distrib,sum_boole,Nat.cast_id] using
      sum_congr (s₁:=univ) rfl (fun i _ => eq i)
  have total : ∑ i ∈ S, v i = (pop Y c : ℤ) - pop Y a := by
    have eq (i : Fin n) : (if Y i = a ∨ Y i = b ∨ Y i = c then v i else 0) = v i := by
      by_cases hi : Y i = a ∨ Y i = b ∨ Y i = c
      · exact if_pos hi
      · rw [if_neg hi]
        push_neg at hi
        simp [v,hi.1,hi.2.2]
    unfold S
    rw [sum_filter]
    simp only [eq,v,sum_sub_distrib,sum_boole,pop]
  have param (i) (hi : i ∈ S) (j) : Y i j = b j + (c j - b j) * v i := by
    have := mid j
    rcases (mem_filter.mp hi).2 with hi|hi|hi
    · simp [v,hi,ne.2.1]; omega
    · simp [v,hi,ne.1.symm,ne.2.2]
    · simp [v,hi,ne.2.1.symm]
  have h0 := line_hollow hu S S.equivFin.symm v b c param
  have le : S.card ≤ 9 := (Short.wSizes_iff Fact.out).mp ⟨_,h0⟩ |>.trans_eq cap
  refine ⟨by omega,fun eq => ?_⟩
  have size : S.card = 9 := by omega
  let g : Fin 9 ≃ ↥S := (finCongr size.symm).trans S.equivFin.symm
  have he : ∑ i : Fin 9, v (g i).val = ∑ i ∈ S, v i := by
    calc
      _ = ∑ i : ↥S, v i.val := Fintype.sum_equiv g _ _ (fun i => rfl)
      _ = _ := Finset.sum_attach S v
  have hb (i) : (v i).natAbs ≤ 1 := by unfold v; split_ifs <;> decide
  have hd : (3:ℤ) ∣ ∑ i : Fin 9, v (g i).val := by
    apply div _ (line_hollow hu S g v b c param)
    · exact ⟨0,fun j => if j = 0 then 1 else 0,fun i => by simp⟩
    · exact fun i => (hb _).trans (Nat.one_le_pow 2685 2 (by decide))
  rw [he,total] at hd
  omega

assert_kernel_only line_hollow
assert_kernel_only midpoint
end Zakharov.Transport
