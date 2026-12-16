import TetraStereo.Combinatorics.GeoColumnGap
import TetraStereo.Combinatorics.GeoColumnDet

/-!
# Interpolation distributions at an interior triangle point

The signed minors give the three barycentric numerators of any
additional point. Subtract them from seven copies of the interior
numerators. This admits the additional label with mass at least 1/7
while keeping the prescribed planar lattice point, including when a
label coincides with an anchor.
-/
namespace Zakharov.Slice
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)} {o i j : Fin m} {u v : ℤ}

def InteriorTriangle (b : Fin 3 → Row (Fin m)) (o i j : Fin m) (u v : ℤ) :=
  ∃ a d c : ℤ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a+d+c = minor b o i j ∧
    a*b 0 o+d*b 0 i+c*b 0 j = minor b o i j*u ∧
    a*b 1 o+d*b 1 i+c*b 1 j = minor b o i j*v ∧
    ∀ k, minor b k i j ≤ 7*a ∧ minor b o k j ≤ 7*d ∧ minor b o i k ≤ 7*c

def residual (b : Fin 3 → Row (Fin m)) (o i j k : Fin m) :=
  minor b o i j * delta b o k 2 - minor b o k j * delta b o i 2 -
    minor b o i k * delta b o j 2

private theorem four_mix (b : Fin 3 → Row (Fin m)) (o i j k : Fin m)
    (a d c D : ℤ) (pa : 0 ≤ a) (pd : 0 ≤ d) (pc : 0 ≤ c) (pos : 0 < D)
    (total : a+d+c+D = 7*D) :
    ∃ μ : Fin m → ℝ, (∀ t, 0 ≤ μ t) ∧ (∑ t, μ t) = 1 ∧ 1/7 ≤ μ k ∧
      ∀ r, ((7*D : ℤ) : ℝ) * (∑ t, μ t * (b r t : ℝ)) =
        ((a*b r o + d*b r i + c*b r j + D*b r k : ℤ) : ℝ) := by
  let N := ((7*D : ℤ) : ℝ)
  have nz : 0 < N := by unfold N; exact_mod_cast (by omega : 0 < 7*D)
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
    have bound : (1/7:ℝ)*N = D := by unfold N; push_cast; ring
    rw [bound]
    unfold w
    rw [if_pos rfl]
    exact le_add_of_nonneg_left (nn k)
  · change N * ∑ t, w t / N * (b r t : ℝ) = _
    simp only [div_mul_eq_mul_div,column_sum_div,mul_div_cancel₀ _ nz.ne']
    simp [w,add_mul,ite_mul,sum_add_distrib]

theorem interpolation (h : InteriorTriangle b o i j u v) :
    ∃ A : ℤ, ∀ k, ∃ μ : Fin m → ℝ, Column b u v μ ∧ 1/7 ≤ μ k ∧
      ((7 * minor b o i j : ℤ) : ℝ) * (∑ t, μ t * (b 2 t : ℝ)) =
        ((7*A + residual b o i j k : ℤ) : ℝ) := by
  obtain ⟨a,d,c,ha,hd,hc,mass,hx,hy,cap⟩ := h
  let D := minor b o i j
  have pos : 0 < D := by unfold D; omega
  refine ⟨a*b 2 o + d*b 2 i + c*b 2 j,fun k => ?_⟩
  let e := minor b k i j
  let f := minor b o k j
  let g := minor b o i k
  have sum : e + f + g = D := by unfold e f g D minor delta; ring
  have hor (r : Fin 3) (ne : r ≠ 2) :
      e * b r o + f * b r i + g * b r j = D * b r k := by
    unfold e f g D minor delta
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;> ring
  have ⟨he,hf,hg⟩ : e ≤ 7*a ∧ f ≤ 7*d ∧ g ≤ 7*c := cap k
  change a+d+c = D at mass
  obtain ⟨μ,nn,tot,large,avg⟩ := four_mix b o i j k (7*a-e) (7*d-f) (7*c-g) D
    (sub_nonneg.mpr he) (sub_nonneg.mpr hf)
    (sub_nonneg.mpr hg) pos (by omega)
  have atRow (r : Fin 3) (ne : r ≠ 2) (z : ℤ)
      (hz : a*b r o + d*b r i + c*b r j = D*z) :
      ∑ t, μ t * (b r t : ℝ) = z := by
    apply mul_left_cancel₀ (show ((7*D : ℤ) : ℝ) ≠ 0 by
      exact_mod_cast (show 7*D ≠ 0 by omega))
    rw [avg r]
    exact_mod_cast (show (7*a-e)*b r o + (7*d-f)*b r i + (7*c-g)*b r j + D*b r k =
      7*D*z by linear_combination 7*hz - hor r ne)
  refine ⟨μ,⟨nn,tot,atRow 0 (by decide) u hx,atRow 1 (by decide) v hy⟩,large,?_⟩
  change ((7 * D : ℤ) : ℝ) * _ = _
  rw [avg 2]
  apply congrArg (Int.cast (R:=ℝ))
  change _ = 7 * _ + (D * (b 2 k - b 2 o) - f * (b 2 i - b 2 o) - g * (b 2 j - b 2 o))
  linear_combination -b 2 o * sum

theorem tiny_strong (h : InteriorTriangle b o i j u v) :
    ∀ k, ∃ μ : Fin m → ℝ, Column b u v μ ∧ 1/7 ≤ μ k := by
  obtain ⟨_,mix⟩ := interpolation h
  intro k
  obtain ⟨μ,hμ,large,_⟩ := mix k
  exact ⟨μ,hμ,large⟩

assert_kernel_only interpolation
assert_kernel_only tiny_strong
end Zakharov.Slice
