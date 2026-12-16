import TetraStereo.Combinatorics.LeapClockCosts

/-! # Removing the first-return weights with no density-limit assumption -/
namespace TetraStereo.Combinatorics.Universal.Erasure.Clocks
open Filter Set Real
open scoped Topology
noncomputable section
variable {ι : Type} (C : Clocks ι)

def weighted (x : ℝ) := C.first (2*x) / growth (2*x) / 8

theorem weighted_eq {x : ℝ} (p : 0 < x) :
    C.weighted x = x/(2*exp x) *
      ∑ i ∈ C.seen (2*x), (x-C.time i/2)*(2*x/C.time i) := by
  rw [weighted,growth,show 2*x/2 = x by ring,first]
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have e := (C.mem _ _).mp hi
  have g := C.pos i
  rw [hinge,max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le g e))]
  field_simp
  ring

theorem plain_nonneg {x : ℝ} (p : 0 < x) : 0 ≤ C.plain x := by
  refine mul_nonneg (by positivity : 0 ≤ x/(2*exp x)) (Finset.sum_nonneg fun i hi => ?_)
  have m := (C.mem i _).mp hi
  linarith

theorem plain_le {x : ℝ} (p : 0 < x) : C.plain x ≤ C.weighted x := by
  rw [plain,C.weighted_eq p]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i hi
  have m := (C.mem _ _).mp hi
  exact le_mul_of_one_le_right (by linarith) ((one_le_div (C.pos i)).mpr m)

theorem density_delay {x : ℝ} (p : 0 < x) :
    C.density (2*x) ≤ 4 * exp 1 * C.plain (x+1) := by
  have e : C.count (2*x) ≤ ∑ i ∈ C.seen (2*(x+1)), (x+1 - C.time i/2) := by
    calc
      _ = ∑ _i ∈ C.seen (2*x), (1:ℝ) := by simp [count]
      _ ≤ ∑ i ∈ C.seen (2*x), (x+1 - C.time i/2) := by
        apply Finset.sum_le_sum
        intro i hi
        linarith only [(C.mem i _).mp hi]
      _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro i hi
          exact (C.mem _ _).mpr (((C.mem _ _).mp hi).trans (by linarith))
        intro i hi _
        linarith only [(C.mem i _).mp hi]
  have nn := C.count_nonneg (2*x)
  calc
    C.density (2*x) = 4 * exp 1 * (x / (2 * exp (x+1)) * C.count (2*x)) := by
      rw [density,Real.exp_add,show 2*x/2 = x by ring]
      field_simp; ring
    _ ≤ _ := by unfold plain; gcongr; linarith

/-- Early periods are charged at the earlier cutoff. All late periods
have relative weight at most k. -/
theorem split_bound {x k : ℝ} (p : 0 < x) (hk : 1 < k) :
    C.weighted x ≤ k * C.plain x +
      C.density (2*(x/k)) * (k*x^2 * exp (-((1-1/k)*x))) := by
  have kp : 0 < k := zero_lt_one.trans hk
  have l : 2*(x/k) ≤ 2*x := by gcongr; exact div_le_self p.le hk.le
  have eq : (C.seen (2*x)).filter (fun i => C.time i ≤ 2*(x/k)) = C.seen (2*(x/k)) := by
    ext i
    simp only [Finset.mem_filter,C.mem]
    exact and_iff_right_of_imp (fun a => a.trans l)
  have single (i : ι) (hi : i ∈ C.seen (2*x)) :
      (x - C.time i/2)*(2*x/C.time i) ≤
      k * (x-C.time i/2) + if C.time i ≤ 2*(x/k) then 4*x^2 else 0 := by
    have m := (C.mem _ _).mp hi
    have q := C.pos i
    split
    · apply le_add_of_nonneg_of_le (mul_nonneg kp.le (by linarith))
      have b : 2*x/C.time i ≤ 4*x := by
        rw [div_le_iff₀ q]
        nlinarith only [mul_le_mul_of_nonneg_left (C.lower i) p.le]
      exact (mul_le_mul (show x-C.time i/2 ≤ x by linarith) b (by positivity) p.le).trans
        (by linarith)
    rename_i big
    rw [add_zero,mul_comm k]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [div_le_iff₀ q]
    have e : 2*x/k ≤ C.time i := by rw [mul_div_assoc]; exact (lt_of_not_ge big).le
    linarith only [(div_le_iff₀ kp).mp e]
  have s := Finset.sum_le_sum single
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,eq,Finset.sum_const,
    nsmul_eq_mul] at s
  rw [C.weighted_eq p]
  refine (mul_le_mul_of_nonneg_left s (show 0 ≤ x/(2*exp x) by positivity)).trans ?_
  rw [plain,mul_add,← mul_assoc,mul_comm _ k,mul_assoc]
  apply le_of_eq
  congr 1
  rw [density,count,show 2*(x/k)/2 = x/k by ring,show -((1-1/k)*x) = x/k-x by ring,
    Real.exp_sub]
  field_simp; ring

theorem density_bounded {B : ℝ} (b : ∀ᶠ x in atTop, C.plain x ≤ B) :
    ∀ᶠ L in atTop, C.density L ≤ 4 * exp 1 * B := by
  have shift : Tendsto (fun L : ℝ => L/2+1) atTop atTop :=
    tendsto_atTop_mono (fun L => show L/2 ≤ L/2+1 by linarith)
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [shift.eventually b,eventually_gt_atTop (0:ℝ)] with L h p
  have e := C.density_delay (show 0 < L/2 by positivity)
  rw [show 2*(L/2)=L by ring] at e
  exact e.trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem weights_vanish {B : ℝ} (bp : 0 < B) (b : ∀ᶠ x in atTop, C.plain x ≤ B) :
    Tendsto (fun x => C.weighted x - C.plain x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let k := 1 + ε/(2*B)
  have hk : 1 < k := lt_add_of_pos_right _ (by positivity)
  have kp := zero_lt_one.trans hk
  let r := 1-1/k
  have rp : 0 < r := sub_pos.mpr ((div_lt_one kp).mpr hk)
  have lt : Tendsto (fun x : ℝ => 2*(x/k)) atTop atTop :=
    (tendsto_id.atTop_div_const kp).const_mul_atTop (by norm_num)
  have sm : Tendsto (fun x : ℝ =>
      4 * exp 1 * B * (k*x^2 * exp (-(r*x)))) atTop (𝓝 0) := by
    have v := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop rp)).const_mul (4*exp 1*B*k/r^2)
    rw [mul_zero] at v
    apply v.congr'
    filter_upwards with x
    change 4*exp 1*B*k/r^2 * ((r*x)^2 * exp (-(r*x))) = _
    field_simp
  filter_upwards [b,lt.eventually (C.density_bounded b),sm.eventually
    (gt_mem_nhds (show 0 < ε/2 by positivity)),eventually_gt_atTop (0:ℝ)] with x s h v p
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr (C.plain_le p))]
  have main := (C.split_bound p hk).trans_lt (add_lt_add_right
    ((mul_le_mul_of_nonneg_right h (show 0 ≤ k*x^2 * exp (-(r*x)) by positivity)).trans_lt v) _)
  have q : (k-1)*B = ε/2 := by unfold k; field_simp; ring
  linarith only [main,q,mul_le_mul_of_nonneg_left s (sub_nonneg.mpr hk.le)]

end
assert_kernel_only weighted_eq
assert_kernel_only plain_le
assert_kernel_only density_delay
assert_kernel_only split_bound
assert_kernel_only density_bounded
assert_kernel_only weights_vanish
end TetraStereo.Combinatorics.Universal.Erasure.Clocks
