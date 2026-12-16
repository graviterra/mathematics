import TetraStereo.Combinatorics.SpatLayouts

/-!
# Interior points from four extremal sites

Two offsets A,B from the proposed center have positive determinant D.
Start with weight D for every label. Cancel their total offset by a
signed change at A,B, then add a balanced combination of four labels
until the weights are strictly positive. This also treats quadrilaterals
whose diagonal crossing lies in no open triangle of vertices.
-/
namespace Zakharov.Slice.Spatial
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)} {u v : ℤ}

private theorem interior_of_weights (ne : 0 < m) (W : Fin m → ℤ)
    (pos : ∀ i, 0 < W i)
    (x : ∑ i, W i * (b 0 i-u) = 0)
    (y : ∑ i, W i * (b 1 i-v) = 0) : Interior b u v := by
  let N := ∑ i, (W i:ℝ)
  have pn : 0 < N := by
    haveI : Nonempty (Fin m) := ⟨⟨0,ne⟩⟩
    exact sum_pos (fun i _ => by exact_mod_cast pos i) univ_nonempty
  let θ := fun i => (W i:ℝ)/N
  have pp (i) : 0 < θ i := div_pos (by exact_mod_cast pos i) pn
  have eq (f : Fin m → ℤ) (k : ℤ) (h : ∑ i, W i * (f i-k) = 0) :
      ∑ i, θ i * (f i:ℝ) = k := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,sub_eq_zero] at h
    simp only [θ,div_mul_eq_mul_div,column_sum_div]
    apply (div_eq_iff pn.ne').mpr
    rw [mul_comm]
    unfold N
    exact_mod_cast h
  refine ⟨θ,pp,fun i => (pp i).le,?_,eq _ _ x,eq _ _ y⟩
  unfold θ
  rw [column_sum_div]
  exact div_self pn.ne'

theorem surround (i j l r : Fin m) (a c d e : ℤ)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (det : 0 < (b 0 i-u)*(b 1 j-v) - (b 1 i-v)*(b 0 j-u))
    (x : a*(b 0 i-u)+c*(b 0 j-u)+d*(b 0 l-u)+e*(b 0 r-u)=0)
    (y : a*(b 1 i-v)+c*(b 1 j-v)+d*(b 1 l-v)+e*(b 1 r-v)=0) : Interior b u v := by
  let X (s) := b 0 s-u
  let Y (s) := b 1 s-v
  let D := X i*Y j-Y i*X j
  let A := (∑ s, X s)*Y j-(∑ s, Y s)*X j
  let B := X i*(∑ s, Y s)-Y i*(∑ s, X s)
  let t := max 0 (max A B)
  have tn : 0 ≤ t := le_max_left _ _
  have pa : 0 ≤ t*a-A := sub_nonneg.mpr
    (le_trans (le_trans (le_max_left A B) (le_max_right _ _))
      (le_mul_of_one_le_right tn (by omega)))
  have pc : 0 ≤ t*c-B := sub_nonneg.mpr
    (le_trans (le_trans (le_max_right A B) (le_max_right _ _))
      (le_mul_of_one_le_right tn (by omega)))
  let W (s) := D + (if s=i then t*a-A else 0) + (if s=j then t*c-B else 0) +
    (if s=l then t*d else 0) + (if s=r then t*e else 0)
  have pos (s) : 0 < W s := by
    have pp : 0 < D := det
    have pd := mul_nonneg tn hd
    have pe := mul_nonneg tn he
    unfold W
    split_ifs <;> omega
  have moment (F : Fin m → ℤ) (bal : a*F i+c*F j+d*F l+e*F r=0) :
      ∑ s, W s * F s = D * (∑ s, F s) - A * F i - B * F j := by
    simp [W,add_mul,ite_mul,sum_add_distrib,←mul_sum]
    linear_combination t * bal
  refine interior_of_weights (Nat.zero_lt_of_lt i.isLt) W pos ?_ ?_
  · rw [moment X x]
    unfold A B D
    ring
  · rw [moment Y y]
    unfold A B D
    ring

assert_kernel_only surround
end Zakharov.Slice.Spatial
