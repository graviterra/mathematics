import TetraStereo.HollowDeterminant

/-! The Jacobian and the last integer in a circuit volume estimate. -/
noncomputable section
namespace Hollow.Simplex
open Set MeasureTheory
variable {n u : ℕ} {L : Vec (n+1)} {b : ℕ → ℝ}

theorem minor_gap {s p m N : ℕ}
    (hm : 0 < m) (hp : m ≤ p) (hn : 0 < N) (hs : N < s+p+m) :
    (1 - (s : ℝ) / N - (p : ℝ) / N) / ((p : ℝ) / N) ≤ Real.log m := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have np : (0 : ℝ) < N := by exact_mod_cast hn
  have ge : (m : ℝ) ≤ p := by exact_mod_cast hp
  have pp := mp.trans_le ge
  have lo : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have aux : (N : ℝ) + 1 ≤ s + p + m := by exact_mod_cast hs
  calc
    _ = ((N : ℝ) - s - p) / p := by field_simp
    _ ≤ ((m : ℝ) - 1) / p := div_le_div_of_nonneg_right (by linarith) pp.le
    _ ≤ ((m : ℝ) - 1) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr lo) mp ge
    _ = 1 - (m : ℝ)⁻¹ := by field_simp
    _ ≤ _ := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr mp)
      rw [Real.log_inv] at h
      linarith

def moved (A : Vec (n+1) →ₗ[ℝ] Vec (n+1)) (c : Vec (n+1))
    (P : Set (Vec (n+1))) := (fun y => c + y) '' (A '' P)

theorem Frame.image_bound (e : Frame u L b)
    (A : Vec (n+1) →ₗ[ℝ] Vec (n+1)) (c : Vec (n+1)) (P : Set (Vec (n+1)))
    (hx : Shadow u (moved A c P)) (sub : moved A c P ⊆ region L 1)
    (hm : 0 < |LinearMap.det A|)
    (gap : (Bary.tail b n - u / L 0) / (u / L 0) ≤ Real.log |LinearMap.det A|) :
    (n+1).factorial * (volume P).toReal ≤ ((f u n : ℝ)^2 / u) ∧
    ((n+1).factorial * (volume P).toReal = ((f u n : ℝ)^2 / u) →
      |LinearMap.det A| = 1 ∧ moved A c P = exampleBody u n) := by
  have hv : (volume (moved A c P)).toReal =
      |LinearMap.det A| * (volume P).toReal := by
    unfold moved
    rw [image_add_left, measure_preimage_add, volume.addHaar_image_linearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le]
  obtain ⟨lim,eq⟩ := e.sharp hx sub hm gap
  rw [hv,mul_left_comm] at lim eq
  exact ⟨(mul_le_mul_iff_right₀ hm).mp lim, fun h => eq (congrArg (_ * ·) h)⟩

theorem Frame.minor_bound (e : Frame u L b)
    (A : Vec (n+1) →ₗ[ℝ] Vec (n+1)) (c : Vec (n+1)) (P : Set (Vec (n+1)))
    (hx : Shadow u (moved A c P)) (sub : moved A c P ⊆ region L 1)
    {s p m N : ℕ} (hm : 0 < m) (hp : m ≤ p) (hn : 0 < N) (hs : N < s+p+m)
    (det : |LinearMap.det A| = m)
    (tail : Bary.tail b n = 1 - (s : ℝ) / N) (last : (u : ℝ) / L 0 = (p : ℝ) / N) :
    (n+1).factorial * (volume P).toReal ≤ ((f u n : ℝ)^2 / u) ∧
    ((n+1).factorial * (volume P).toReal = ((f u n : ℝ)^2 / u) →
      |LinearMap.det A| = 1 ∧ moved A c P = exampleBody u n) := by
  apply e.image_bound A c P hx sub
  · rw [det]; exact_mod_cast hm
  rw [det,tail,last]
  exact minor_gap hm hp hn hs

end Hollow.Simplex

assert_kernel_only Hollow.Simplex.minor_gap
assert_kernel_only Hollow.Simplex.Frame.image_bound
assert_kernel_only Hollow.Simplex.Frame.minor_bound
#print axioms Hollow.Simplex.Frame.minor_bound
