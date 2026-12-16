import TetraStereo.Combinatorics.GeoColumnGap
import TetraStereo.Combinatorics.GeoColumnDet

/-!
# Individual column separation from pointwise triangle witnesses

For a given label one triangle supports two different distributions.
The factor eighteen gives positive mass at every label after averaging,
and factor three at the selected label permits transferring one third
of the mass between any two labels in its column.
-/
namespace Zakharov.Slice
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

private theorem point_mix (b : Fin 3 → Row (Fin m)) (o i j k : Fin m)
    (a d c D M : ℤ) (pm : 0 < M) (pa : 0 ≤ a) (pd : 0 ≤ d) (pc : 0 ≤ c) (pos : 0 < D)
    (total : a+d+c+D = M*D) :
    ∃ μ : Fin m → ℝ, (∀ t, 0 ≤ μ t) ∧ (∑ t, μ t) = 1 ∧ 1/(M:ℝ) ≤ μ k ∧
      ∀ r, ((M*D : ℤ) : ℝ) * (∑ t, μ t * (b r t : ℝ)) =
        ((a*b r o + d*b r i + c*b r j + D*b r k : ℤ) : ℝ) := by
  let N := ((M*D : ℤ) : ℝ)
  have nz : 0 < N := by unfold N; exact_mod_cast (mul_pos pm pos)
  let w (t) := (if t = o then (a:ℝ) else 0) + (if t = i then (d:ℝ) else 0)
    + (if t = j then (c:ℝ) else 0) + (if t = k then (D:ℝ) else 0)
  let μ := fun t => w t / N
  have nn (t) : 0 ≤ (if t = o then (a:ℝ) else 0) + (if t = i then (d:ℝ) else 0)
      + (if t = j then (c:ℝ) else 0) := by
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;>
      split <;> first | exact le_rfl | exact_mod_cast pa | exact_mod_cast pd | exact_mod_cast pc
  have total' : ∑ t, w t = N := by
    simpa [w,sum_add_distrib,N] using congrArg (Int.cast (R:=ℝ)) total
  refine ⟨μ,fun t => div_nonneg (add_nonneg (nn t) ?_) nz.le,?_,?_,fun r => ?_⟩
  · split
    · exact_mod_cast pos.le
    · exact le_rfl
  · rw [column_sum_div,total',div_self nz.ne']
  · apply (le_div_iff₀ nz).mpr
    have bound : (1/(M:ℝ):ℝ)*N = D := by
      unfold N
      rw [Int.cast_mul,←mul_assoc,one_div,inv_mul_cancel₀ (by exact_mod_cast pm.ne'),one_mul]
    rw [bound]
    unfold w
    rw [if_pos rfl]
    exact le_add_of_nonneg_left (nn k)
  · change N * ∑ t, w t / N * (b r t : ℝ) = _
    simp only [div_mul_eq_mul_div,column_sum_div,mul_div_cancel₀ _ nz.ne']
    simp [w,add_mul,ite_mul,sum_add_distrib]

private theorem point_weight {u v a d c : ℤ} {o i j : Fin m}
    (hD : 0 < minor b o i j) (mass : a+d+c = minor b o i j)
    (hx : a*b 0 o+d*b 0 i+c*b 0 j = minor b o i j*u)
    (hy : a*b 1 o+d*b 1 i+c*b 1 j = minor b o i j*v)
    (k : Fin m) (M : ℤ) (pm : 0 < M)
    (cap : minor b k i j ≤ M*a ∧ minor b o k j ≤ M*d ∧ minor b o i k ≤ M*c) :
    ∃ μ : Fin m → ℝ, Column b u v μ ∧ 1/(M:ℝ) ≤ μ k := by
  let D := minor b o i j
  have pos : 0 < D := hD
  let e := minor b k i j
  let f := minor b o k j
  let g := minor b o i k
  have sum : e + f + g = D := by unfold e f g D minor delta; ring
  have hor (r : Fin 3) (ne : r ≠ 2) :
      e * b r o + f * b r i + g * b r j = D * b r k := by
    unfold e f g D minor delta
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;> ring
  have ⟨he,hf,hg⟩ : e ≤ M*a ∧ f ≤ M*d ∧ g ≤ M*c := cap
  change a+d+c = D at mass
  obtain ⟨μ,nn,tot,large,avg⟩ := point_mix b o i j k (M*a-e) (M*d-f) (M*c-g) D M pm
    (sub_nonneg.mpr he) (sub_nonneg.mpr hf)
    (sub_nonneg.mpr hg) pos (by linear_combination M * mass - sum)
  have atRow (r : Fin 3) (ne : r ≠ 2) (z : ℤ)
      (hz : a*b r o + d*b r i + c*b r j = D*z) :
      ∑ t, μ t * (b r t : ℝ) = z := by
    apply mul_left_cancel₀ (show ((M*D : ℤ) : ℝ) ≠ 0 by
      exact_mod_cast (mul_pos pm pos).ne')
    rw [avg r]
    exact_mod_cast (show (M*a-e)*b r o + (M*d-f)*b r i + (M*c-g)*b r j + D*b r k =
      M*D*z by linear_combination M*hz - hor r ne)
  exact ⟨μ,⟨nn,tot,atRow 0 (by decide) u hx,atRow 1 (by decide) v hy⟩,large⟩

theorem point_gap (ho : HollowImage b) (area : ∀ o i j, |minor b o i j| ≤ 18)
    (points : ∀ r, ∃ (o i j : Fin m) (a c d u v : ℤ),
      0 < minor b o i j ∧ minor b o i j ≤ 18 ∧ 0 < a ∧ 0 < c ∧ 0 < d ∧
      a+c+d = minor b o i j ∧
      a*b 0 o+c*b 0 i+d*b 0 j = minor b o i j*u ∧
      a*b 1 o+c*b 1 i+d*b 1 j = minor b o i j*v ∧
      minor b r i j ≤ 3*a ∧ minor b o r j ≤ 3*c ∧ minor b o i r ≤ 3*d)
    {i j : Fin m} (hx : b 0 i = b 0 j) (hy : b 1 i = b 1 j) : |b 2 i - b 2 j| ≤ 3 := by
  obtain ⟨o,p,r,a,c,d,u,v,hD,_,ha,hc,hd,mass,X,Y,cap⟩ := points i
  have strong : ∀ k, ∃ μ : Fin m → ℝ, Column b u v μ ∧ 1/216 ≤ μ k := by
    intro k
    have he := (abs_le.mp (area k p r)).2
    have hf := (abs_le.mp (area o k r)).2
    have hg := (abs_le.mp (area o p k)).2
    obtain ⟨μ,hμ,large⟩ := point_weight hD mass X Y k 18 (by decide) (by omega)
    exact ⟨μ,hμ,le_trans (by norm_num) large⟩
  obtain ⟨θ,pos,center⟩ := positive_column strong (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨μ,base,large⟩ := point_weight hD mass X Y i 3 (by decide) cap
  norm_num at large
  let ν (t) := μ t - (if t = i then 1/3 else 0) + (if t = j then 1/3 else 0)
  have shift (x : Fin m → ℝ) : ∑ t, ν t * x t =
      (∑ t, μ t * x t) - (x i - x j) / 3 := by
    simp [ν,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,ite_mul]
    ring
  have other : Column b u v ν := by
    refine ⟨fun t => ?_,?_,?_,?_⟩
    · refine add_nonneg (sub_nonneg.mpr ?_) ?_
      · split
        · next eq => exact eq.symm ▸ large
        · exact base.1 t
      · split <;> norm_num
    · simpa only [mul_one,base.2.1,sub_self,zero_div,sub_zero] using shift (fun _ => 1)
    · rw [shift,hx,sub_self,zero_div,sub_zero,base.2.2.1]
    · rw [shift,hy,sub_self,zero_div,sub_zero,base.2.2.2]
  have gap := column_gap ho pos center base other
  rw [shift,sub_sub_cancel,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3),
    div_le_iff₀ (by norm_num),one_mul] at gap
  exact_mod_cast gap

assert_kernel_only point_gap
end Zakharov.Slice
