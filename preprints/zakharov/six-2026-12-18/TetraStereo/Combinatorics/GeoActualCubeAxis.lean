import TetraStereo.Combinatorics.GeoActualCubeSites

/-!
# Parity at a cube corner

The corners at indices 4, 10 and 12 are independent directions from
corner 0. Their midpoints are occupied, so on any integral affine
output the three corners have the parity of the initial corner.
The opposite pairs have equal sums. A sum of at most one forces a
constant output, as does a sum of two with initial value one.
-/
namespace Zakharov.Family.ModelFilter.Cube
open Ten Finset

private theorem interval {a b c d e f g h i j k : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i) (hk : 0 ≤ k)
    (p : a+e=2*c) (q : a+h=2*f) (r : a+i=2*j)
    (b1 : a+k=b+i) (b2 : a+k=d+h) (b3 : a+k=e+g)
    (low : a+k<2 ∨ a+k=2 ∧ a=1) :
    a=e ∧ a=h ∧ a=i := by omega

theorem axis {Y : Array20} (s : Fin 14 → Fin 20)
    (sites : ∀ k, Y (s k) = model2[k.val]?.getD 0)
    (r : Row (Fin 20)) (gen : Generated Y (fun _ => True) r)
    (pos : ∀ i, 0 ≤ r i) (var : ¬ ∀ i, r i = r (s 0)) :
    2 ≤ r (s 0) + r (s 13) ∧ (r (s 0) + r (s 13) = 2 → r (s 0) ≠ 1) := by
  by_contra bad
  have low : r (s 0) + r (s 13) < 2 ∨
      r (s 0) + r (s 13) = 2 ∧ r (s 0) = 1 := by omega
  obtain ⟨m,c,hm,v,hv⟩ := gen
  have eq (k) := hv (s k) trivial
  simp only [sites] at eq
  have e0 : m*r (s 0) = c + (v 0*0 + v 1*0 + v 2*0) := by
    have h := eq 0
    rw [Fin.sum_univ_three] at h
    exact h
  have e1 : m*r (s 1) = c + (v 0*0 + v 1*0 + v 2*1) := by
    have h := eq 1
    rw [Fin.sum_univ_three] at h
    exact h
  have e2 : m*r (s 2) = c + (v 0*0 + v 1*1 + v 2*1) := by
    have h := eq 2
    rw [Fin.sum_univ_three] at h
    exact h
  have e3 : m*r (s 3) = c + (v 0*0 + v 1*2 + v 2*1) := by
    have h := eq 3
    rw [Fin.sum_univ_three] at h
    exact h
  have e4 : m*r (s 4) = c + (v 0*0 + v 1*2 + v 2*2) := by
    have h := eq 4
    rw [Fin.sum_univ_three] at h
    exact h
  have e5 : m*r (s 5) = c + (v 0*1 + v 1*0 + v 2*1) := by
    have h := eq 5
    rw [Fin.sum_univ_three] at h
    exact h
  have e6 : m*r (s 6) = c + (v 0*1 + v 1*1 + v 2*1) := by
    have h := eq 6
    rw [Fin.sum_univ_three] at h
    exact h
  have e9 : m*r (s 9) = c + (v 0*2 + v 1*0 + v 2*1) := by
    have h := eq 9
    rw [Fin.sum_univ_three] at h
    exact h
  have e10 : m*r (s 10) = c + (v 0*2 + v 1*0 + v 2*2) := by
    have h := eq 10
    rw [Fin.sum_univ_three] at h
    exact h
  have e12 : m*r (s 12) = c + (v 0*2 + v 1*2 + v 2*2) := by
    have h := eq 12
    rw [Fin.sum_univ_three] at h
    exact h
  have e13 : m*r (s 13) = c + (v 0*2 + v 1*2 + v 2*3) := by
    have h := eq 13
    rw [Fin.sum_univ_three] at h
    exact h
  have close : r (s 0) = r (s 4) ∧ r (s 0) = r (s 10) ∧ r (s 0) = r (s 12) := by
    refine interval (pos _) (pos (s 1)) (pos (s 3)) (pos _) (pos (s 9)) (pos _) (pos _)
      (pos (s 13)) (c:=r (s 2)) (f:=r (s 5)) (j:=r (s 6)) ?_ ?_ ?_ ?_ ?_ ?_ low
    · apply mul_left_cancel₀ hm
      linear_combination e0 + e4 - 2*e2
    · apply mul_left_cancel₀ hm
      linear_combination e0 + e10 - 2*e5
    · apply mul_left_cancel₀ hm
      linear_combination e0 + e12 - 2*e6
    · apply mul_left_cancel₀ hm
      linear_combination e0 + e13 - e1 - e12
    · apply mul_left_cancel₀ hm
      linear_combination e0 + e13 - e3 - e10
    · apply mul_left_cancel₀ hm
      linear_combination e0 + e13 - e4 - e9
  rw [← close.1] at e4
  rw [← close.2.1] at e10
  rw [← close.2.2] at e12
  have hv0 : v 0 = 0 := by omega
  have hv1 : v 1 = 0 := by omega
  have hv2 : v 2 = 0 := by omega
  apply var
  intro i
  apply mul_left_cancel₀ hm
  rw [hv i trivial,e0,Fin.sum_univ_three]
  simp [hv0,hv1,hv2]

assert_kernel_only axis
end Zakharov.Family.ModelFilter.Cube
