import TetraStereo.Combinatorics.UniversalErasureClocks

/-! # Exact transfer of a counting asymptotic across the first-return hinge -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

def growth (x : ℝ) := exp (x/2) / x^3
def slope (x : ℝ) := 1/2 - 3/x

theorem growth_pos {x : ℝ} (p : 0 < x) : 0 < growth x := by unfold growth; positivity

theorem growth_top : Tendsto growth atTop atTop := by
  have h := (Real.tendsto_exp_div_pow_atTop 3).comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  apply (h.atTop_div_const (by norm_num : (0:ℝ) < 8)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change exp (x/2) / (x/2)^3 / 8 = exp (x/2) / x^3
  field_simp
  norm_num

theorem slope_lim : Tendsto slope atTop (𝓝 (1/2)) := by
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1/2:ℝ))).sub
    ((tendsto_const_nhds (x := (3:ℝ))).div_atTop (tendsto_id (α := ℝ)))

theorem line_deriv (a k : ℝ) {x : ℝ} (p : 0 < x) :
    HasDerivAt (fun t => a * growth t + k) ((a * slope x) * growth x) x := by
  have h := (((((hasDerivAt_id' x).div_const 2).exp).fun_div
    ((hasDerivAt_id' x).fun_pow 3) (by positivity)).const_mul a).add_const k
  unfold growth slope
  convert h using 1
  norm_num
  field_simp

namespace Clocks
variable {ι : Type} (C : Clocks ι) {c : ℝ}

theorem derivative {x : ℝ} (p : 0 < x) :
    HasDerivWithinAt C.first (C.density x * growth x) (Ici x) x := by
  convert C.first_deriv p using 1
  unfold density growth
  field_simp

theorem first_limit (law : Tendsto C.density atTop (𝓝 c)) :
    Tendsto (fun x => C.first x / growth x) atTop (𝓝 (2*c)) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨b,hz',hb⟩ := exists_between hz
    have v := (slope_lim.const_mul b).eventually_lt law (by linarith)
    obtain ⟨a,h⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and v)
    let k := C.first a - b * growth a
    have m := ((tendsto_const_nhds (x := k)).div_atTop growth_top).eventually
      (lt_mem_nhds (by linarith : z-b < 0))
    filter_upwards [eventually_ge_atTop a,m] with y hy q
    have l := image_le_of_deriv_right_le_deriv_boundary
      (f := fun t => b * growth t + k) (f' := fun t => b * slope t * growth t)
      (a := a) (b := y) (fun t ht => (line_deriv b k (h t ht.1).1).continuousAt.continuousWithinAt)
      (fun t ht => (line_deriv b k (h t ht.1).1).hasDerivWithinAt)
      (B := C.first) (B' := fun t => C.density t * growth t)
      (by dsimp [k]; linarith) (C.first_cont (h a le_rfl).1)
      (fun t ht => C.derivative (h t ht.1).1)
      (fun t ht => mul_le_mul_of_nonneg_right (h t ht.1).2.le (growth_pos (h t ht.1).1).le)
      (x := y) ⟨hy,le_rfl⟩
    have g := growth_pos (h y hy).1
    rw [lt_div_iff₀ g] at q ⊢
    linarith
  intro z hz
  obtain ⟨b,hb,hz'⟩ := exists_between hz
  have v := law.eventually_lt (slope_lim.const_mul b) (by linarith)
  obtain ⟨a,h⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and v)
  let k := C.first a - b * growth a
  have m := ((tendsto_const_nhds (x := k)).div_atTop growth_top).eventually
    (gt_mem_nhds (by linarith : (0:ℝ) < z-b))
  filter_upwards [eventually_ge_atTop a,m] with y hy q
  have l := image_le_of_deriv_right_le_deriv_boundary
    (f := C.first) (f' := fun t => C.density t * growth t)
    (a := a) (b := y) (C.first_cont (h a le_rfl).1)
    (fun t ht => C.derivative (h t ht.1).1)
    (B := fun t => b * growth t + k) (B' := fun t => b * slope t * growth t)
    (by dsimp [k]; linarith)
    (fun t ht => (line_deriv b k (h t ht.1).1).continuousAt.continuousWithinAt)
    (fun t ht => (line_deriv b k (h t ht.1).1).hasDerivWithinAt)
    (fun t ht => mul_le_mul_of_nonneg_right (h t ht.1).2.le (growth_pos (h t ht.1).1).le)
    (x := y) ⟨hy,le_rfl⟩
  have g := growth_pos (h y hy).1
  rw [div_lt_iff₀ g] at q ⊢
  linarith

end Clocks

end
assert_kernel_only growth_top
assert_kernel_only slope_lim
assert_kernel_only line_deriv
assert_kernel_only Clocks.derivative
assert_kernel_only Clocks.first_limit
end TetraStereo.Combinatorics.Universal.Erasure
