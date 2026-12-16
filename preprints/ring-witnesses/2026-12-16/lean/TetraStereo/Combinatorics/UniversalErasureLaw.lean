import TetraStereo.Combinatorics.UniversalErasureAsymptotic
import TetraStereo.Combinatorics.UniversalErasureTail

/-! # The erasure law and the exact boundary for preserving an interior profile -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

namespace Clocks

variable {ι : Type} (C : Clocks ι) {c : ℝ}

def loss (L r : ℝ) := C.first L / growth L + C.tail L r

theorem loss_eq (L r : ℝ) (h : 0 < L) :
    C.loss L r =
      L^2 / exp (L/2) * (∑ i ∈ C.seen L, max (L / C.time i - 1) 0) + C.tail L r := by
  rw [loss,← C.first_value h,growth]
  congr 1
  field_simp

theorem loss_uniform (h : Tendsto C.density atTop (𝓝 c)) : Uniform C.loss (2*c) := by
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp (C.first_limit h) (ε/2) (by positivity),
    C.tail_zero h (ε/2) (by positivity)] with L a b
  intro r hr
  rw [Real.dist_eq] at a
  have d := abs_lt.mp a
  have t := abs_le.mp (b r hr)
  rw [loss,abs_le]
  constructor <;> linarith only [d.1,d.2,t.1,t.2]

/-- A one-unit delay sees every erased clock counted at x, regardless of
how closely its first tick approaches the boundary of the original window. -/
theorem loss_lower (x r : ℝ) (p : 0 < x) (hr : 0 ≤ r) :
    C.density x ≤ exp (1/2) * C.loss (x+1) r := by
  let F (i : ι) := max ((x+1) / C.time i - 1) 0
  have lo : C.count x / x ≤ ∑ i ∈ C.seen (x+1), F i := by
    have e : C.count x / x = ∑ _i ∈ C.seen x, (1/x) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one_div,count]
    rw [e]
    refine le_trans (b := ∑ i ∈ C.seen x, F i) (Finset.sum_le_sum fun i h => ?_) ?_
    · have k := div_le_div_of_nonneg_left (by positivity : 0 ≤ x+1) (C.pos i) ((C.mem i x).mp h)
      apply le_trans _ (le_max_left _ _)
      rw [add_div,div_self p.ne'] at k
      linarith
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => le_max_right _ _)
    intro i h
    exact (C.mem i _).mpr (((C.mem i x).mp h).trans (by linarith))
  rw [C.loss_eq _ _ (by positivity)]
  have b := C.tail_nonneg (x+1) r hr
  have nn := C.count_nonneg x
  calc
    _ = exp (1/2) * (x^2 / exp ((x+1)/2) * (C.count x / x)) := by
      rw [show (x+1)/2 = x/2 + 1/2 by ring,Real.exp_add,density]
      field_simp
    _ ≤ exp (1/2) * ((x+1)^2 / exp ((x+1)/2) * (C.count x / x)) := by gcongr; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ (x+1)^2 / exp ((x+1)/2))).trans
        (le_add_of_nonneg_right b)) (exp_pos _).le

variable {G : ℝ → ℝ → ℝ} {A R : ℝ → ℝ}
  (base : Law G A)
  (bal : ∀ᶠ L in atTop, Balance (fun r => G L r - C.loss L r) (R L))

include base bal

theorem erasure_law (h : Tendsto C.density atTop (𝓝 c)) :
    Tendsto (fun L => R L - clip (A L + c/4)) atTop (𝓝 0) :=
  shifted base (C.loss_uniform h) bal

/-- No density limit is assumed in the forward implication. -/
theorem sparse_iff {δ : ℝ} (hd : 0 < δ)
    (sep : ∀ᶠ L in atTop, A L ∈ Icc δ (1-δ)) :
    Tendsto (fun L => R L - A L) atTop (𝓝 0) ↔ Tendsto C.density atTop (𝓝 0) := by
  constructor
  · intro same
    have l := necessary base bal hd sep same
    have f : Tendsto (fun x : ℝ => x+1) atTop atTop :=
      tendsto_atTop_mono (fun x => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_id
    have t := (l.comp f).const_mul (exp (1/2))
    rw [mul_zero] at t
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
      have n := C.count_nonneg x
      unfold density
      positivity
    filter_upwards [eventually_gt_atTop (0:ℝ),f.eventually bal] with x p h
    exact C.loss_lower x _ p h.1.1
  intro z
  apply (C.erasure_law base bal z).congr'
  filter_upwards [sep] with L s
  rw [zero_div,add_zero,clip,min_eq_right (show A L ≤ 1 by linarith only [hd,s.2]),
    max_eq_right (hd.le.trans s.1)]

end Clocks

end
assert_kernel_only Clocks.loss_eq
assert_kernel_only Clocks.loss_uniform
assert_kernel_only Clocks.loss_lower
assert_kernel_only Clocks.erasure_law
assert_kernel_only Clocks.sparse_iff
end TetraStereo.Combinatorics.Universal.Erasure
