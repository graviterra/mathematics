import TetraStereo.Combinatorics.GeoLineNine
import TetraStereo.Combinatorics.GeoNineRows
import TetraStereo.Combinatorics.GeoFlatCover

/-!
# Endpoint congruences on lines with a midpoint

Nine labels on three consecutive sites force the endpoint counts to
agree modulo three. This gives a smaller midpoint budget when they differ.
-/
namespace Zakharov.Cover
open Family Ten Finset
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {Y : Configuration (Fin n) 3}

def pop (Y : Configuration (Fin n) 3) (p : Ten.Point) :=
  #(univ.filter fun i => Y i = p)

def limit (x z : ℕ) := min 4 (if x % 3 = z % 3 then 9 - (x+z) else 8 - (x+z))

theorem point (hp : Pulls B Y) (p : Ten.Point) : pop Y p ≤ 4 := by
  rw [← L_two]
  apply recurs_le stable_two
  refine B.flat (r:=0) _ (fun i => Fin.elim0 i) ?_
  intro j
  obtain ⟨m,c,hm,a,ha⟩ := hp j
  refine ⟨m,c + ∑ l, a l*p l,hm,0,fun i hi => ?_⟩
  rw [ha i trivial, (mem_filter.mp hi).2]
  simp

theorem line (hp : Pulls B Y) (h : SolidClassification) (a m z : Ten.Point)
    (ne : a ≠ m ∧ a ≠ z ∧ m ≠ z) (mid : ∀ j, a j + z j = 2 * m j) :
    pop Y m ≤ limit (pop Y a) (pop Y z) := by
  let S := univ.filter fun i => Y i = a ∨ Y i = m ∨ Y i = z
  let v : Row (Fin n) := fun i => (if Y i = z then 1 else 0) - (if Y i = a then 1 else 0)
  have length : #S = pop Y a + pop Y m + pop Y z := by
    have eq (i : Fin n) : (if Y i = a ∨ Y i = m ∨ Y i = z then 1 else 0 : ℕ) =
        (if Y i = a then 1 else 0) + (if Y i = m then 1 else 0) + (if Y i = z then 1 else 0) := by
      by_cases ha : Y i = a
      · simp [ha,ne.1,ne.2.1]
      by_cases hm : Y i = m
      · simp [hm,ne.1.symm,ne.2.2]
      simp [ha,hm]
    simpa only [S,pop,sum_add_distrib,sum_boole,Nat.cast_id] using
      sum_congr (s₁:=univ) rfl (fun i _ => eq i)
  have total : ∑ i ∈ S, v i = (pop Y z : ℤ) - pop Y a := by
    have eq (i : Fin n) : (if Y i = a ∨ Y i = m ∨ Y i = z then v i else 0) = v i := by
      by_cases hi : Y i = a ∨ Y i = m ∨ Y i = z
      · exact if_pos hi
      · rw [if_neg hi]
        push_neg at hi
        simp [v,hi.1,hi.2.2]
    unfold S
    rw [sum_filter]
    simp only [eq,v,sum_sub_distrib,sum_boole,pop]
  have param (i) (hi : i ∈ S) (j) : Y i j = m j + (z j - m j) * v i := by
    have := mid j
    rcases (mem_filter.mp hi).2 with hi|hi|hi
    · simp [v,hi,ne.2.1]; omega
    · simp [v,hi,ne.1.symm,ne.2.2]
    · simp [v,hi,ne.2.1.symm]
  have gen (j) : Generated (fun i (_ : Fin 1) => v i) (fun i => i ∈ S) (B.b j) := by
    obtain ⟨d,c,hd,b,hb⟩ := hp j
    refine ⟨d,c + ∑ l, b l * m l,hd,fun _ => ∑ l, b l*(z l-m l),fun i hi => ?_⟩
    simp only [hb i trivial,param i hi,Fin.sum_univ_one,mul_add,sum_add_distrib,sum_mul,
      mul_assoc,add_assoc]
  have le := recurs_le stable_three (B.flat (r:=1) S (fun _ => v) gen)
  rw [three_eq h] at le
  have at_cap (he : #S = 9) : pop Y a % 3 = pop Y z % 3 := by
    have hd := B.line_nine S v gen he (nine_sum h)
    rw [total] at hd
    omega
  apply le_min (point hp m)
  split <;> omega

assert_kernel_only line
assert_kernel_only point
end Zakharov.Cover
