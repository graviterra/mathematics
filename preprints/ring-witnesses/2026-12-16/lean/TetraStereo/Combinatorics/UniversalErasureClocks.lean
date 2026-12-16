import TetraStereo.Combinatorics.UniversalErasureThreshold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Local counting and right derivatives of deleted first returns -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

/-- The erased clocks. The lower bound holds for log p with p ≥ 2.
A locally finite schedule permits arbitrary finite or infinite deletions. -/
structure Clocks (ι : Type) where
  time : ι → ℝ
  lower : ∀ i, 1/2 ≤ time i
  seen : ℝ → Finset ι
  mem : ∀ i x, i ∈ seen x ↔ time i ≤ x

namespace Clocks
variable {ι : Type} (C : Clocks ι)

def count (x : ℝ) := ((C.seen x).card : ℝ)

def density (x : ℝ) := C.count x * x / exp (x/2)

def hinge (i : ι) (x : ℝ) := max (1 / C.time i - 1 / x) 0

/-- The missing first-return statistic divided by window length. -/
def first (x : ℝ) := ∑ i ∈ C.seen x, C.hinge i x

theorem pos (i : ι) : 0 < C.time i := lt_of_lt_of_le (by norm_num) (C.lower i)

theorem count_nonneg (x : ℝ) : 0 ≤ C.count x := by unfold count; positivity

theorem first_eq {x b : ℝ} (p : 0 < x) (h : x ≤ b) :
    C.first x = ∑ i ∈ C.seen b, C.hinge i x := by
  apply Finset.sum_subset (s₁ := C.seen x)
  · intro i a
    exact (C.mem _ _).mpr (((C.mem _ _).mp a).trans h)
  intro i _ k
  have e := lt_of_not_ge (mt (C.mem i x).mpr k)
  exact max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le p e.le))

theorem first_value {x : ℝ} (p : 0 < x) :
    x * C.first x = ∑ i ∈ C.seen x, max (x / C.time i - 1) 0 := by
  rw [first,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hinge,mul_max_of_nonneg _ _ p.le,mul_zero,mul_sub,mul_one_div,mul_one_div,div_self p.ne']

theorem first_cont {a b : ℝ} (p : 0 < a) :
    ContinuousOn C.first (Icc a b) := by
  have l : ContinuousOn (fun x => ∑ i ∈ C.seen b, C.hinge i x) (Icc a b) := by
    refine continuousOn_finset_sum _ fun i _ => ?_
    unfold hinge
    apply ContinuousOn.sup
    · exact (continuousOn_const.sub (continuousOn_const.div (continuousOn_id' (Icc a b))
      fun _ h => (p.trans_le h.1).ne'))
    exact continuousOn_const
  exact l.congr (fun _ h => C.first_eq (p.trans_le h.1) h.2)

theorem hinge_deriv {x : ℝ} (p : 0 < x) (i : ι) :
    HasDerivWithinAt (C.hinge i) (if C.time i ≤ x then 1/x^2 else 0) (Ici x) x := by
  split
  · rename_i b
    have a : HasDerivAt (fun y => 1/C.time i - 1/y) (1/x^2) x := by
      simpa [one_div] using (hasDerivAt_inv p.ne').const_sub (1/C.time i)
    apply a.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le (C.pos _) (b.trans hy)))
  rename_i b
  apply (hasDerivWithinAt_const x (Ici x) (0:ℝ)).congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds p (lt_of_not_ge b))] with y hy
  exact max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le hy.1 hy.2.le))

theorem first_deriv {x : ℝ} (p : 0 < x) :
    HasDerivWithinAt C.first (C.count x / x^2) (Ici x) x := by
  have z := HasDerivWithinAt.fun_sum (u := C.seen (x+1)) (fun i _ => C.hinge_deriv p i)
  have f : (C.seen (x+1)).filter (fun i => C.time i ≤ x) = C.seen x := by
    ext i
    simp only [Finset.mem_filter, C.mem]
    exact and_iff_right_of_imp fun h => h.trans (by linarith)
  rw [← Finset.sum_filter,f,Finset.sum_const,nsmul_eq_mul,mul_one_div] at z
  apply z.congr_of_eventuallyEq_of_mem _ self_mem_Ici
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds p (by linarith : x < x+1))] with y hy
  exact C.first_eq hy.1 hy.2.le

end Clocks

end
assert_kernel_only Clocks.first_eq
assert_kernel_only Clocks.first_value
assert_kernel_only Clocks.first_cont
assert_kernel_only Clocks.hinge_deriv
assert_kernel_only Clocks.first_deriv
end TetraStereo.Combinatorics.Universal.Erasure
