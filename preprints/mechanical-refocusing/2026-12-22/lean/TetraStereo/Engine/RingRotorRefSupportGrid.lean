import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportCycle
import TetraStereo.Engine.RingRotorRefSupportStick

/-!
# Quarter times lie on a reciprocal grid for every positive turning level
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff



variable {f V q v : ℝ → ℝ} {T a h t x : ℝ}

theorem Quarter.grid (Q : Quarter f q v T a) (hw : Work f V)
    (odd : ∀ x, f (-x) = -f x) (en : ∀ t ∈ Icc 0 T, (v t)^2/2 + V (q t) = V a)
    (hh : 0 < h) (p : ∀ q v, Motion f q v → |q h| = |q 0|) :
    f a ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ T = h/(2*n) := by
  have arc := Q.arc hw en
  refine ⟨Q.no_stick arc odd hh p,?_⟩
  obtain ⟨u,w,m,z,e,d,pos⟩ := Q.half arc
  have t := Q.time
  obtain ⟨y,r,b,y0,yt,rt,zero⟩ := m.full_cycle (by positivity) z e d pos odd
  have L : 0 < 2*(2*T) := by positivity
  have eq := p _ _ (b.repeat_motion L yt rt)
  simp only [Function.comp_apply,toIcoMod_apply_left,y0,abs_zero,abs_eq_zero] at eq
  have k := toIcoMod_add_toIcoDiv_zsmul L 0 h
  rw [zsmul_eq_mul] at k
  obtain ⟨n,e⟩ : ∃ n : ℤ, h = (n:ℝ)*(2*T) := by
    rcases zero _ (toIcoMod_mem_Ico' L h) eq with l|l
    · refine ⟨2*toIcoDiv L 0 h,?_⟩
      push_cast
      rw [l] at k
      linarith
    refine ⟨1+2*toIcoDiv L 0 h,?_⟩
    push_cast
    rw [l] at k
    linarith
  have pn : 0 < (n:ℝ) := pos_of_mul_pos_left (e ▸ hh) (by positivity : 0 ≤ 2*T)
  have pp : 0 < n := by exact_mod_cast pn
  have nn : 0 < n.toNat := by omega
  refine ⟨n.toNat,nn,(eq_div_iff (by positivity)).mpr ?_⟩
  rw [show (n.toNat : ℝ) = (n:ℝ) by exact_mod_cast Int.toNat_of_nonneg pp.le,e]
  ring

assert_kernel_only Quarter.grid



end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
