import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockRecovery

/-! # Half-wave bounds without singular period integrals -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Cycles

open Set Real Filter Endpoint Refocus
open scoped Topology InnerProductSpace

variable {f : ℝ → ℝ} {q v : ℝ → ℝ} {a b c t k : ℝ}

def Bounds (f : ℝ → ℝ) := ∀ x, ∃ l ∈ Icc (1:ℝ) 2, f x = -l*x

def wr (q v : ℝ → ℝ) (k a t : ℝ) :=
  sin (k*(t-a)) * v t - k * cos (k*(t-a)) * q t

theorem wronskian (m : Motion f q v) (hk : k * (b-a) = π) (hab : a < b) :
    ∃ x ∈ Ioo a b, sin (k*(x-a)) * (f (q x) + k^2 * q x) =
      k * (q b + q a) / (b-a) := by
  have der (t : ℝ) : HasDerivAt (wr q v k a)
      (sin (k*(t-a)) * (f (q t) + k^2 * q t)) t := by
    have s := ((hasDerivAt_id' t).sub_const a).const_mul k
    convert (s.sin.mul (m.velocity t)).sub ((s.cos.const_mul k).mul (m.position t)) using 1
    ring
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (wr q v k a) _ hab
    (continuous_iff_continuousAt.mpr (fun t => (der t).continuousAt)).continuousOn (fun t _ => der t)
  refine ⟨x,hx,e.trans ?_⟩
  simp only [wr,hk,sub_self,mul_zero,sin_zero,cos_zero,cos_pi,sin_pi]
  ring

theorem zero_window (m : Motion f q v) (h : Bounds f) (a : ℝ) :
    ∃ t ∈ Icc a (a+π), q t = 0 := by
  have p : a < a + π := lt_add_of_pos_right a pi_pos
  have cq := continuous_iff_continuousAt.mpr (fun t => (m.position t).continuousAt)
  obtain ⟨x,hx,e⟩ := wronskian m (k := 1) (by ring) p
  obtain ⟨l,hl,he⟩ := h (q x)
  have sp := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hx.1) (show x-a < π by linarith [hx.2])
  norm_num [he] at e
  by_contra! hn
  have nonzero (u : ℝ) (hu : u ∈ Icc a (a+π)) : 0 < q x * q u := by
    by_contra! bad
    have z : (0 : ℝ) ∈ q '' Icc a (a+π) := by
      have ii : OrdConnected (q '' Icc a (a+π)) := (isPreconnected_Icc.image q cq.continuousOn).ordConnected
      rcases mul_nonpos_iff.mp bad with ⟨p₁,p₂⟩|⟨p₁,p₂⟩
      · exact ii.out (mem_image_of_mem q hu) (mem_image_of_mem q (Ioo_subset_Icc_self hx)) ⟨p₂,p₁⟩
      · exact ii.out (mem_image_of_mem q (Ioo_subset_Icc_self hx)) (mem_image_of_mem q hu) ⟨p₁,p₂⟩
    obtain ⟨t,ht,eq⟩ := z
    exact hn t ht eq
  have good := add_pos (nonzero (a+π) (right_mem_Icc.mpr p.le))
    (nonzero a (left_mem_Icc.mpr p.le))
  have eq := congrArg (fun u : ℝ => q x * u) e
  dsimp at eq
  have pl := mul_nonneg (mul_nonneg sp.le (sub_nonneg.mpr hl.1)) (sq_nonneg (q x))
  rw [← mul_div_assoc] at eq
  have pos := div_pos (show 0 < q x * (q (a+π) + q a) by linarith) pi_pos
  nlinarith only [pos,pl,eq]

assert_kernel_only wronskian
assert_kernel_only zero_window
end TetraStereo.Engine.RingSaddle.Passage.Cycles
end
