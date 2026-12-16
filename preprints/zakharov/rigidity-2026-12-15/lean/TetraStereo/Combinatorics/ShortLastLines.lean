import TetraStereo.Combinatorics.ShortLastLift
import TetraStereo.Combinatorics.ShortLastNine

/-!
# Congruences on three-site lines of a single lift

Retain the two common transverse coordinates together with the position
on the line. A nonconstant zero sum would lift to the original list.
At size nine, the parameter itself is one of the bounded affine readings.
-/
namespace Zakharov.Last.ChartLift
open Cover Family EmptySimplexPacking Ten Finset
open scoped Classical
variable {p n : ℕ} (C : ChartLift p n)

theorem line_hollow [Fact p.Prime] (S : Finset (Fin n)) (g : Fin 9 ≃ ↥S)
    (v : Row (Fin n)) (m z : Ten.Point)
    (param : ∀ i ∈ S, ∀ j, C.Y i j = m j + (z j - m j) * v i) :
    Hollow p (fun a => (Fin.cons (v (g a).val : ZMod p) (C.Z (g a).val) : Fin 3 → ZMod p)) := by
  intro a ha s t
  apply g.injective
  apply Subtype.ext
  let i (q) := (g (a q)).val
  apply C.hollow i _ s t
  have hv : ∑ q, (v (i q) : ZMod p) = 0 := by
    simpa [i,sum_apply] using congrFun ha 0
  funext l
  cases l using Fin.addCases with
  | left l =>
    simpa [i,sum_apply] using congrFun ha l.succ
  | right l =>
    have e (q) := param (i q) (g _).property l
    simp only [sum_apply,Fin.append_right,Pi.zero_apply,e,Int.cast_add,Int.cast_mul,
      sum_add_distrib,← mul_sum,hv]
    simp [nsmul_eq_mul]

set_option exponentiation.threshold 2700 in
theorem divisor [Fact p.Prime] (hp : 2^1048576 < p)
    (S : Finset (Fin n)) (v : Row (Fin n)) (m z : Ten.Point)
    (param : ∀ i ∈ S, ∀ j, C.Y i j = m j + (z j - m j) * v i)
    (hb : ∀ i, (v i).natAbs ≤ 1) (size : S.card = 9) :
    (3:ℤ) ∣ ∑ i ∈ S, v i := by
  let g : Fin 9 ≃ ↥S := (finCongr size.symm).trans S.equivFin.symm
  have he : ∑ i : Fin 9, v (g i).val = ∑ i ∈ S, v i := by
    calc
      _ = ∑ i : ↥S, v i.val := Fintype.sum_equiv g _ _ (fun i => rfl)
      _ = _ := Finset.sum_attach S v
  rw [← he]
  apply nine_prime hp (C.line_hollow S g v m z param)
  · exact ⟨0,fun j => if j = 0 then 1 else 0,fun i => by simp⟩
  · exact fun i => (hb _).trans (Nat.one_le_pow 2685 2 (by decide))

theorem point (a : Ten.Point) : pop C.Y a ≤ 4 := by
  rw [← L_two]
  refine C.flats (r:=0) (by decide) _ (fun _ _ => 0) ?_
  intro j
  obtain ⟨m,c,hm,u,hu⟩ := C.pull j
  refine ⟨m,c + ∑ l, u l*a l,hm,0,fun i hi => ?_⟩
  rw [hu i trivial, (mem_filter.mp hi).2]
  simp

/-- The same parameter and counting identity as in Cover.line,
now for one fixed prime in place of a recurring family. -/
theorem line [Fact p.Prime] (hp : 2^1048576 < p) (a m z : Ten.Point)
    (ne : a ≠ m ∧ a ≠ z ∧ m ≠ z) (mid : ∀ j, a j + z j = 2 * m j) :
    pop C.Y m ≤ limit (pop C.Y a) (pop C.Y z) := by
  have div := C.divisor hp
  clear hp
  let S := univ.filter fun i => C.Y i = a ∨ C.Y i = m ∨ C.Y i = z
  let v : Row (Fin n) := fun i => (if C.Y i = z then 1 else 0) - (if C.Y i = a then 1 else 0)
  have length : #S = pop C.Y a + pop C.Y m + pop C.Y z := by
    have eq (i : Fin n) : (if C.Y i = a ∨ C.Y i = m ∨ C.Y i = z then 1 else 0 : ℕ) =
        (if C.Y i = a then 1 else 0) + (if C.Y i = m then 1 else 0) + (if C.Y i = z then 1 else 0) := by
      by_cases ha : C.Y i = a
      · simp [ha,ne.1,ne.2.1]
      by_cases hm : C.Y i = m
      · simp [hm,ne.1.symm,ne.2.2]
      simp [ha,hm]
    simpa only [S,pop,sum_add_distrib,sum_boole,Nat.cast_id] using
      sum_congr (s₁:=univ) rfl (fun i _ => eq i)
  have total : ∑ i ∈ S, v i = (pop C.Y z : ℤ) - pop C.Y a := by
    have eq (i : Fin n) : (if C.Y i = a ∨ C.Y i = m ∨ C.Y i = z then v i else 0) = v i := by
      by_cases hi : C.Y i = a ∨ C.Y i = m ∨ C.Y i = z
      · exact if_pos hi
      · rw [if_neg hi]
        push_neg at hi
        simp [v,hi.1,hi.2.2]
    unfold S
    rw [sum_filter]
    simp only [eq,v,sum_sub_distrib,sum_boole,pop]
  have param (i) (hi : i ∈ S) (j) : C.Y i j = m j + (z j - m j) * v i := by
    have := mid j
    rcases (mem_filter.mp hi).2 with hi|hi|hi
    · simp [v,hi,ne.2.1]; omega
    · simp [v,hi,ne.1.symm,ne.2.2]
    · simp [v,hi,ne.2.1.symm]
  have gen (j) : Generated (fun i (_ : Fin 1) => v i) (fun i => i ∈ S) (C.b j) := by
    obtain ⟨d,c,hd,b,hb⟩ := C.pull j
    refine ⟨d,c + ∑ l, b l * m l,hd,fun _ => ∑ l, b l*(z l-m l),fun i hi => ?_⟩
    simp only [hb i trivial,param i hi,Fin.sum_univ_one,mul_add,sum_add_distrib,sum_mul,
      mul_assoc,add_assoc]
  have le := C.flats (r:=1) (by decide) S (fun _ => v) gen
  change S.card ≤ L 3 at le
  rw [three_exact] at le
  have at_cap (he : #S = 9) : pop C.Y a % 3 = pop C.Y z % 3 := by
    have hb (i) : (v i).natAbs ≤ 1 := by unfold v; split_ifs <;> decide
    have hd := div S v m z param hb he
    rw [total] at hd
    omega
  apply le_min (C.point m)
  split <;> omega

assert_kernel_only line_hollow
assert_kernel_only divisor
assert_kernel_only line
end Zakharov.Last.ChartLift
