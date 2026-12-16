import TetraStereo.Combinatorics.LeapClockWeights

/-! # From costs to thresholds and back, including clipping -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

theorem half_eventually (P : ℝ → Prop) :
    (∀ᶠ L in atTop, P (L/2)) ↔ (∀ᶠ x in atTop, P x) := by
  constructor
  · intro h
    filter_upwards [(tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)).eventually h]
      with x hx
    change P (2*x/2) at hx
    rwa [show 2*x/2 = x by ring] at hx
  exact fun h => (tendsto_id.atTop_div_const (show (0:ℝ)<2 by norm_num)).eventually h

theorem half_bounds (W : ℝ → ℝ) : SameBounds (fun L => W (L/2)) W :=
  ⟨fun _ => forall_congr' fun z => forall_congr' fun _ => half_eventually (fun x => z < W x),
   fun _ => forall_congr' fun z => forall_congr' fun _ => half_eventually (fun x => W x < z)⟩

namespace Clocks
variable {ι : Type} (C : Clocks ι)

theorem tail_of_bound {B : ℝ} (b : ∀ᶠ L in atTop, C.density L ≤ B) :
    Uniform C.tail 0 := by
  have half := tendsto_id.atTop_div_const (show (0:ℝ)<2 by norm_num)
  have fourth := tendsto_id.atTop_div_const (show (0:ℝ)<4 by norm_num)
  have e := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp fourth).const_mul (512*B)
  rw [mul_zero] at e
  intro ε he
  filter_upwards [half.eventually b,e.eventually (gt_mem_nhds he),eventually_ge_atTop (0:ℝ)]
    with L h sm p
  intro r hr
  rw [sub_zero,abs_of_nonneg (C.tail_nonneg _ _ hr.1)]
  exact (C.tail_bound p hr).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 512 by norm_num)) (by positivity)).trans sm.le)

/-- Uniform approximation at every memory setting, including both endpoints. -/
theorem loss_plain {B : ℝ} (bp : 0 < B) (b : ∀ᶠ x in atTop, C.plain x ≤ B) :
    Uniform (fun L r => C.loss L r - 8*C.plain (L/2)) 0 := by
  have e := (C.weights_vanish bp b).comp (tendsto_id.atTop_div_const (show (0:ℝ)<2 by norm_num))
  have t := C.tail_of_bound (C.density_bounded b)
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp e (ε/16) (by positivity),
    t (ε/2) (by positivity)] with L hh hs
  intro r hr
  change dist (C.weighted (L/2) - C.plain (L/2)) 0 < ε/16 at hh
  rw [Real.dist_eq,sub_zero,weighted,show 2*(L/2)=L by ring] at hh
  obtain ⟨l,u⟩ := abs_lt.mp hh
  obtain ⟨a,b'⟩ := abs_le.mp (hs r hr)
  rw [loss,abs_le]
  constructor <;> linarith only [l,u,a,b']

theorem loss_of_plain {d : ℝ} (h : Tendsto C.plain atTop (𝓝 d)) :
    Uniform C.loss (2*(4*d)) := by
  have bp : 0 < |d|+1 := by positivity
  have u := C.loss_plain bp (h.eventually (ge_mem_nhds
    (show d < |d|+1 from (le_abs_self d).trans_lt (by linarith))))
  have e := h.comp (tendsto_id.atTop_div_const (show (0:ℝ)<2 by norm_num))
  intro ε he
  filter_upwards [u (ε/2) (by positivity), Metric.tendsto_nhds.mp e (ε/16) (by positivity)]
    with L a b
  intro r hr
  change dist (C.plain (L/2)) d < ε/16 at b
  rw [Real.dist_eq] at b
  obtain ⟨l,v⟩ := abs_lt.mp b
  obtain ⟨p,q⟩ := abs_le.mp (a r hr)
  rw [abs_le]
  constructor <;> linarith only [p,q,l,v]

variable {G : ℝ → ℝ → ℝ} {A R : ℝ → ℝ}
  (base : Law G A)
  (bal : ∀ᶠ L in atTop, Balance (fun r => G L r - C.loss L r) (R L))

include base bal in
theorem plain_clipped {d : ℝ} (h : Tendsto C.plain atTop (𝓝 d)) :
    Tendsto (fun L => R L - clip (A L + d)) atTop (𝓝 0) := by
  have q := shifted base (C.loss_of_plain h) bal
  rwa [show 4*d/4=d by ring] at q

include base bal in
theorem plain_bounded {a : ℝ} (floor : ∀ᶠ L in atTop, a ≤ A L)
    (room : ∀ᶠ L in atTop, R L < 1) :
    ∀ᶠ x in atTop, C.plain x ≤ |a|+2 := by
  apply (half_eventually _).mp
  filter_upwards [base 1 zero_lt_one,bal,floor,room,eventually_gt_atTop (0:ℝ)]
    with L law h lo hi p
  have w := C.plain_le (show 0 < L/2 by positivity)
  rw [weighted,show 2*(L/2)=L by ring] at w
  have b := h.2.2 hi
  dsimp only [loss] at b
  have v := (abs_le.mp (law _ h.1)).2
  have t := C.tail_nonneg L _ h.1.1
  linarith only [w,b,v,t,lo,hi,neg_le_abs a]

include base bal in
theorem contrast_plain {a : ℝ} (floor : ∀ᶠ L in atTop, a ≤ A L)
    (inside : ∀ᶠ L in atTop, R L ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun L => (R L - A L) - C.plain (L/2)) atTop (𝓝 0) := by
  have h := C.plain_bounded base bal floor (inside.mono fun _ p => p.2)
  have u := C.loss_plain (by positivity) h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [u ε he,base ε he,bal,inside] with L q law b p
  have eq := le_antisymm (b.2.1 p.1) (b.2.2 p.2)
  obtain ⟨s,t⟩ := abs_le.mp (law _ b.1)
  obtain ⟨v,w⟩ := abs_le.mp (q _ b.1)
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith only [eq,s,t,v,w,he]

include base bal in
theorem contrast_bounds {a : ℝ} (floor : ∀ᶠ L in atTop, a ≤ A L)
    (inside : ∀ᶠ L in atTop, R L ∈ Ioo (0:ℝ) 1) :
    SameBounds (fun L => R L - A L) C.plain :=
  (SameBounds.close (C.contrast_plain base bal floor inside)).trans (half_bounds C.plain)

include base bal in
theorem contrast_limit {d δ : ℝ} (hd : 0 < δ)
    (sep : ∀ᶠ L in atTop, A L + d ∈ Icc δ (1-δ)) :
    Tendsto (fun L => R L - A L) atTop (𝓝 d) ↔ Tendsto C.plain atTop (𝓝 d) := by
  constructor
  · intro h
    have lo : ∀ᶠ L in atTop, δ-d ≤ A L := sep.mono fun _ e => by linarith only [e.1]
    have inside : ∀ᶠ L in atTop, R L ∈ Ioo (0:ℝ) 1 := by
      filter_upwards [sep,Metric.tendsto_nhds.mp h δ hd] with L e p
      rw [Real.dist_eq] at p
      obtain ⟨v,w⟩ := abs_lt.mp p
      constructor <;> linarith only [e.1,e.2,v,w]
    exact ((C.contrast_bounds base bal lo inside).limit d).mp h
  intro h
  have q := (C.plain_clipped base bal h).add_const d
  rw [zero_add] at q
  apply q.congr'
  filter_upwards [sep] with L e
  rw [clip,min_eq_right (show A L+d ≤ 1 by linarith only [hd,e.2]),
    max_eq_right (hd.le.trans e.1)]
  ring

end Clocks
end
assert_kernel_only Clocks.tail_of_bound
assert_kernel_only Clocks.loss_plain
assert_kernel_only Clocks.loss_of_plain
assert_kernel_only Clocks.plain_clipped
assert_kernel_only Clocks.plain_bounded
assert_kernel_only Clocks.contrast_plain
assert_kernel_only Clocks.contrast_bounds
assert_kernel_only Clocks.contrast_limit
end TetraStereo.Combinatorics.Universal.Erasure
