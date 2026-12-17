import TetraStereo.Combinatorics.GeoLineCap

/-!
# Two tetrahedra sharing their six midpoint sites

On one tetrahedron, twice the four corner populations plus the six
midpoint allowances is at most 42. Adding the two inequalities counts
every site twice. No plane bound or integer programming is required.
-/
namespace Zakharov.Cover
open Ten Family Finset
open scoped Classical

private theorem four (a b c d : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : d ≤ 4) :
    2*(a+b+c+d) + (limit a b + limit a c + limit a d +
      limit b c + limit b d + limit c d) ≤ 42 := by
  have check4 : ∀ w x y z : Fin 5,
      2*(w.val+x.val+y.val+z.val) +
        (limit w x + limit w y + limit w z + limit x y + limit x z + limit y z) ≤ 42 := by
    set_option maxHeartbeats 1000000 in decide +kernel
  exact check4 ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩

theorem mid_triangle (a b c : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    a+b+c+limit a b+limit a c+limit b c ≤ 18 ∧
    (a+b+c+limit a b+limit a c+limit b c = 18 →
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < limit a b ∧ 0 < limit a c ∧ 0 < limit b c) := by
  have check3 : ∀ x y z : Fin 5,
      x.val+y.val+z.val+limit x y+limit x z+limit y z ≤ 18 ∧
      (x.val+y.val+z.val+limit x y+limit x z+limit y z = 18 →
      0 < x.val ∧ 0 < y.val ∧ 0 < z.val ∧ 0 < limit x y ∧ 0 < limit x z ∧ 0 < limit y z) := by
    set_option maxHeartbeats 1000000 in decide +kernel
  exact check3 ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩

def site3 (j : ℕ) := model2[j]?.getD 0

private def sum3 (w : ℕ → ℕ) :=
  w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7+w 8+w 9+w 10+w 11+w 12+w 13

theorem count3 {n : ℕ} (Y : Configuration (Fin n) 3) (mem : ∀ i, Y i ∈ model2) :
    sum3 (fun j => pop Y (site3 j)) = n := by
  have one : model2.all (fun p => decide (sum3 (fun j => if p = site3 j then 1 else 0) = 1)) := by
    decide +kernel
  have eq (i : Fin n) : sum3 (fun j => if Y i = site3 j then 1 else 0) = 1 :=
    of_decide_eq_true (List.all_eq_true.mp one (Y i) (mem i))
  simpa only [sum3,pop,sum_add_distrib,Finset.sum_boole,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] using
      (Finset.sum_congr (s₁:=univ) rfl (fun i _ => eq i))


theorem double_bound {n : ℕ} {f : Family 5 n} (B : Base f 3)
    (h : SolidClassification) (fit : Fits (fun i j => B.b j i) model2) : n ≤ 42 := by
  obtain ⟨Y,mem,hp⟩ := fit
  have gen : Pulls B Y := hp
  have cnt := count3 Y mem
  dsimp only [sum3] at cnt
  have l0_4 := line gen h (site3 0) (site3 2) (site3 4) (by decide +kernel) (by decide +kernel)
  have l0_10 := line gen h (site3 0) (site3 5) (site3 10) (by decide +kernel) (by decide +kernel)
  have l0_12 := line gen h (site3 0) (site3 6) (site3 12) (by decide +kernel) (by decide +kernel)
  have l1_3 := line gen h (site3 1) (site3 2) (site3 3) (by decide +kernel) (by decide +kernel)
  have l1_9 := line gen h (site3 1) (site3 5) (site3 9) (by decide +kernel) (by decide +kernel)
  have l1_13 := line gen h (site3 1) (site3 7) (site3 13) (by decide +kernel) (by decide +kernel)
  have l3_9 := line gen h (site3 3) (site3 6) (site3 9) (by decide +kernel) (by decide +kernel)
  have l3_13 := line gen h (site3 3) (site3 8) (site3 13) (by decide +kernel) (by decide +kernel)
  have l4_10 := line gen h (site3 4) (site3 7) (site3 10) (by decide +kernel) (by decide +kernel)
  have l4_12 := line gen h (site3 4) (site3 8) (site3 12) (by decide +kernel) (by decide +kernel)
  have l9_13 := line gen h (site3 9) (site3 11) (site3 13) (by decide +kernel) (by decide +kernel)
  have l10_12 := line gen h (site3 10) (site3 11) (site3 12) (by decide +kernel) (by decide +kernel)
  have c₁ := four _ _ _ _ (point gen (site3 0)) (point gen (site3 4))
    (point gen (site3 10)) (point gen (site3 12))
  have c₂ := four _ _ _ _ (point gen (site3 1)) (point gen (site3 3))
    (point gen (site3 9)) (point gen (site3 13))
  omega

assert_kernel_only double_bound

assert_kernel_only four
assert_kernel_only mid_triangle
assert_kernel_only count3
end Zakharov.Cover
