import TetraStereo.Combinatorics.LeapClockBalance

/-! # Exact density converse at all finite shifts

An active set gives a supporting line to the unweighted return sum.
At a fixed positive increment the secant bounds the count from above,
and a negative increment gives the reverse bound. -/
namespace TetraStereo.Combinatorics.Universal.Erasure.Clocks
open Filter Set Real
open scoped Topology
noncomputable section
variable {ι : Type} (C : Clocks ι)

theorem plain_of_first {d : ℝ}
    (h : Tendsto (fun L => C.first L / growth L) atTop (𝓝 (8*d))) :
    Tendsto C.plain atTop (𝓝 d) := by
  have w : Tendsto C.weighted atTop (𝓝 d) := by
    have e := (h.comp (tendsto_id.const_mul_atTop (show (0:ℝ)<2 by norm_num))).div_const 8
    rw [show 8*d/8=d by ring] at e
    exact e
  have b : ∀ᶠ x in atTop, C.plain x ≤ |d|+1 := by
    filter_upwards [w.eventually (ge_mem_nhds
      (show d < |d|+1 from (le_abs_self d).trans_lt (by linarith))),
      eventually_gt_atTop (0:ℝ)] with x hx xp
    exact (C.plain_le xp).trans hx
  have eq := w.sub (C.weights_vanish (by positivity) b)
  simpa only [sub_zero,sub_sub_cancel] using eq

theorem plain_of_density {d : ℝ} (h : Tendsto C.density atTop (𝓝 (4*d))) :
    Tendsto C.plain atTop (𝓝 d) := by
  apply C.plain_of_first
  have e := C.first_limit h
  rwa [show 2*(4*d)=8*d by ring] at e

def raw (x : ℝ) := ∑ i ∈ C.seen (2*x), (x-C.time i/2)

theorem support (x h : ℝ) :
    C.raw x + C.count (2*x) * h ≤ C.raw (x+h) := by
  have e : C.raw x + C.count (2*x)*h =
      ∑ i ∈ C.seen (2*x), (x+h-C.time i/2) := by
    rw [raw,count,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e,raw]
  rcases le_total x (x+h) with sm|lg
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact (C.mem _ _).mpr (((C.mem _ _).mp hi).trans (by linarith))
    intro i hi _
    linarith only [(C.mem i _).mp hi]
  apply Finset.sum_le_sum_of_subset_of_nonpos
  · intro i hi
    exact (C.mem _ _).mpr (((C.mem _ _).mp hi).trans (by linarith))
  intro i _ hi
  rw [C.mem] at hi
  linarith

def changeAt (x h : ℝ) :=
  4 * (C.plain (x+h) * exp h * (1-h/(x+h)) - C.plain x)

theorem change_bound (h : ℝ) :
    ∀ᶠ x in atTop, C.density (2*x)*h ≤ C.changeAt x h := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (-h)] with x xp b
  have xh : 0 < x+h := by linarith
  have eq : C.changeAt x h = 2*x/exp x * (C.raw (x+h) - C.raw x) := by
    rw [changeAt,plain,plain,raw,raw,Real.exp_add]
    field_simp
    ring
  rw [eq,density,show 2*x/2=x by ring]
  have e : C.count (2*x) * h ≤ C.raw (x+h) - C.raw x := by linarith only [C.support x h]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left e (show 0 ≤ 2*x/exp x by positivity))
  ring

theorem change_limit {d : ℝ} (lim : Tendsto C.plain atTop (𝓝 d)) (h : ℝ) :
    Tendsto (fun x => C.changeAt x h / h) atTop (𝓝 (4*(d*exp h-d)/h)) := by
  have shift := tendsto_atTop_add_const_right atTop h tendsto_id
  have rat := (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := h)).div_atTop shift)
  have e := (((((lim.comp shift).mul_const (exp h)).mul rat).sub lim).const_mul 4).div_const h
  rw [sub_zero,mul_one] at e
  exact e

theorem density_of_plain {d : ℝ} (lim : Tendsto C.plain atTop (𝓝 d)) :
    Tendsto C.density atTop (𝓝 (4*d)) := by
  have der : Tendsto (fun h => 4*(d*exp h-d)/h) (𝓝[≠] (0:ℝ)) (𝓝 (4*d)) := by
    have s := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)).const_mul (4*d)
    rw [Real.exp_zero,mul_one] at s
    apply s.congr'
    filter_upwards with h
    simp only [smul_eq_mul,zero_add]
    ring
  suffices Tendsto (fun x => C.density (2*x)) atTop (𝓝 (4*d)) by
    have e := this.comp (tendsto_id.atTop_div_const (show (0:ℝ)<2 by norm_num))
    apply e.congr'
    filter_upwards with L
    change C.density (2*(L/2)) = C.density L
    rw [show 2*(L/2)=L by ring]
  apply tendsto_order.mpr
  constructor
  · intro z zl
    obtain ⟨h,hn,hz⟩ := ((show ∀ᶠ h in 𝓝[<] (0:ℝ), h < 0 from self_mem_nhdsWithin).and
      ((der.mono_left (nhdsLT_le_nhdsNE _)).eventually (lt_mem_nhds zl))).exists
    filter_upwards [C.change_bound h,(C.change_limit lim h).eventually (lt_mem_nhds hz)]
      with x e g
    by_contra! bad
    exact (e.trans_lt ((lt_div_iff_of_neg hn).mp g)).not_ge (mul_le_mul_of_nonpos_right bad hn.le)
  intro z zl
  obtain ⟨h,hp,hz⟩ := ((show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin).and
    ((der.mono_left (nhdsGT_le_nhdsNE _)).eventually (gt_mem_nhds zl))).exists
  filter_upwards [C.change_bound h,(C.change_limit lim h).eventually (gt_mem_nhds hz)]
    with x e g
  exact lt_of_mul_lt_mul_right (e.trans_lt ((div_lt_iff₀ hp).mp g)) hp.le

theorem density_iff {G : ℝ → ℝ → ℝ} {A R : ℝ → ℝ} {d δ : ℝ} (base : Law G A)
    (bal : ∀ᶠ L in atTop, Balance (fun r => G L r - C.loss L r) (R L))
    (hd : 0 < δ) (sep : ∀ᶠ L in atTop, A L + d ∈ Icc δ (1-δ)) :
    Tendsto (fun L => R L - A L) atTop (𝓝 d) ↔ Tendsto C.density atTop (𝓝 (4*d)) :=
  (C.contrast_limit base bal hd sep).trans ⟨C.density_of_plain,C.plain_of_density⟩

end
assert_kernel_only plain_of_first
assert_kernel_only plain_of_density
assert_kernel_only support
assert_kernel_only change_bound
assert_kernel_only change_limit
assert_kernel_only density_of_plain
assert_kernel_only density_iff
end TetraStereo.Combinatorics.Universal.Erasure.Clocks
