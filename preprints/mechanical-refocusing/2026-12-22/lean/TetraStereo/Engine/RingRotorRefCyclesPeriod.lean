import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesRoots

/-! # Uniform period bounds by comparing consecutive nodes -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Cycles

open Set Real Filter Endpoint Refocus
open scoped Topology InnerProductSpace

variable {f : ℝ → ℝ} {q v : ℝ → ℝ} {a b c t k : ℝ}

theorem nodes (m : Motion f q v) (h : Bounds f) (ne : q c ≠ 0) :
    ∃ a b, a < b ∧ q a = 0 ∧ q b = 0 ∧ ∀ x ∈ Ioo a b, q x ≠ 0 := by
  have cq := continuous_iff_continuousAt.mpr (fun t => (m.position t).continuousAt)
  have cl : IsClosed {t | q t = 0} := isClosed_eq cq continuous_const
  have left := zero_window m h (c-π)
  rw [sub_add_cancel] at left
  obtain ⟨a,⟨ha,za⟩,top⟩ := (isCompact_Icc.inter_right cl).exists_isGreatest
    (show (Icc (c-π) c ∩ {t | q t = 0}).Nonempty from left)
  obtain ⟨b,⟨hb,zb⟩,bot⟩ := (isCompact_Icc.inter_right cl).exists_isLeast
    (show (Icc c (c+π) ∩ {t | q t = 0}).Nonempty from zero_window m h c)
  change q a = 0 at za
  refine ⟨a,b,lt_of_lt_of_le (ha.2.lt_of_ne (by rintro rfl; contradiction)) hb.1,za,zb,?_⟩
  intro x hx hz
  rcases le_total x c with u|u
  · exact hx.1.not_ge (top ⟨⟨ha.1.trans hx.1.le,u⟩,hz⟩)
  exact hx.2.not_ge (bot ⟨⟨u,hx.2.le.trans hb.2⟩,hz⟩)

theorem distance (m : Motion f q v) (h : Bounds f) (hab : a < b) (za : q a = 0)
    (zb : q b = 0) (clear : ∀ x ∈ Ioo a b, q x ≠ 0) :
    2 * (b-a) ∈ Icc (√2 * π) (2*π) := by
  let k := π / (b-a)
  have ht := sub_pos.mpr hab
  have hp : 0 < k := div_pos pi_pos ht
  have hk : k * (b-a) = π := div_mul_cancel₀ _ ht.ne'
  obtain ⟨x,hx,e⟩ := wronskian m hk hab
  have sp := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp (sub_pos.mpr hx.1))
    (show k * (x-a) < π by rw [← hk]; exact mul_lt_mul_of_pos_left (sub_lt_sub_right hx.2 _) hp)
  obtain ⟨l,hl,he⟩ := h (q x)
  rw [za,zb,he,add_zero,mul_zero,zero_div] at e
  have d := (mul_eq_zero.mp e).resolve_left sp.ne'
  have eq : k^2 = l := mul_right_cancel₀ (clear x hx) (by linarith)
  have low : 1 ≤ k := by nlinarith [hl.1]
  have up : k ≤ √2 := by nlinarith [hl.2,sqrt_nonneg (2:ℝ),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · rw [← hk,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_left up (sqrt_nonneg 2),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]) ht.le
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right low ht.le]) (by norm_num)


theorem reflect (m : Motion f q v) (hf : ContDiff ℝ 1 f) (odd : ∀ y, f (-y) = -f y)
    (za : q a = 0) (t : ℝ) : q (2*a-t) = -q t := by
  have rev := m.reverse a
  have n : Motion f (fun r => -q (a-r)) (fun r => v (a-r)) := by
    constructor
    · intro r
      simpa using (rev.position r).neg
    · intro r
      simpa only [odd,show -(fun t => -v (a-t)) = (fun t => v (a-t)) from
        funext (fun _ => neg_neg _)] using (rev.velocity r).neg
  have e := ((m.shift a).unique hf n (by simp [za]) (by simp) (t-a)).1
  simp only [show a+(t-a) = t by ring,show a-(t-a) = 2*a-t by ring] at e
  linarith

theorem periodic (m : Motion f q v) (h : Bounds f) (hf : ContDiff ℝ 1 f)
    (odd : ∀ y, f (-y) = -f y) :
    ∃ T ∈ Icc (√2 * π) (2*π), Function.Periodic q T := by
  by_cases eq : ∀ t, q t = 0
  · exact ⟨2*π,right_mem_Icc.mpr (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]) pi_pos.le),fun t => by rw [eq,eq]⟩
  obtain ⟨t,ne⟩ := not_forall.mp eq
  obtain ⟨a,b,hab,za,zb,clear⟩ := nodes m h ne
  refine ⟨_,distance m h hab za zb clear,fun x => ?_⟩
  rw [show x+2*(b-a) = 2*b-(2*a-x) by ring,reflect m hf odd zb,reflect m hf odd za,neg_neg]

assert_kernel_only nodes
assert_kernel_only distance
assert_kernel_only reflect
assert_kernel_only periodic
end TetraStereo.Engine.RingSaddle.Passage.Cycles
end
