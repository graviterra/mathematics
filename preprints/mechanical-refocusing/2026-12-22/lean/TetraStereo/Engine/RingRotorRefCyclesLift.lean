import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesRecurrence

/-! # Exact slowing of the free part of an axial orbit -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Cycles

open Set Real Filter Endpoint Refocus
open scoped Topology InnerProductSpace

variable {f : ℝ → ℝ} {q v : ℝ → ℝ} {a b c t k : ℝ}
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {d : X} {Q V : ℝ → X}

def axial (d : X) (g : ℝ → ℝ) (x : X) := g ⟪d,x⟫_ℝ • d

def free (d : X) := ContinuousLinearMap.id ℝ X - (innerSL ℝ d).smulRight d

theorem orth (hd : ⟪d,d⟫_ℝ = 1) (x : X) : ⟪d,free d x⟫_ℝ = 0 := by
  simp [free,inner_sub_right,real_inner_smul_right,show ‖d‖^2 = 1 by simpa using hd]

theorem project (hd : ⟪d,d⟫_ℝ = 1) (m : Motion (axial d f) Q V) :
    Motion f (fun t => ⟪d,Q t⟫_ℝ) (fun t => ⟪d,V t⟫_ℝ) := by
  constructor
  · exact fun t => (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t (m.position t)
  · intro t
    have e : f ⟪d,Q t⟫_ℝ = ⟪d,axial d f (Q t)⟫_ℝ := by simp [axial,real_inner_smul_right,show ‖d‖^2 = 1 by simpa using hd]
    rw [e]
    exact (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t (m.velocity t)

theorem ballistic (hd : ⟪d,d⟫_ℝ = 1) (m : Motion (axial d f) Q V) (t : ℝ) :
    free d (Q t) = free d (Q 0) + t • free d (V 0) := by
  have dv (r : ℝ) : HasDerivAt (fun y => free d (V y)) 0 r := by
    have h : free d (axial d f (Q r)) = 0 := by
      simp [free,axial,show ‖d‖^2 = 1 by simpa using hd]
    rw [← h]
    exact (free d).hasFDerivAt.comp_hasDerivAt r (m.velocity r)
  have vel (r) : free d (V r) = free d (V 0) :=
    is_const_of_deriv_eq_zero (fun y => (dv y).differentiableAt) (fun y => (dv y).deriv) r 0
  have dq (r : ℝ) : HasDerivAt (fun y => free d (Q y) - y • free d (V 0)) 0 r := by
    have p : HasDerivAt (fun y => free d (Q y)) (free d (V r)) r :=
      (free d).hasFDerivAt.comp_hasDerivAt r (m.position r)
    rw [vel r] at p
    simpa using p.sub ((hasDerivAt_id' r).smul_const (free d (V 0)))
  have e := is_const_of_deriv_eq_zero (fun y => (dq y).differentiableAt)
    (fun y => (dq y).deriv) t 0
  exact sub_eq_iff_eq_add.mp (by simpa using e)

theorem slow (hd : ⟪d,d⟫_ℝ = 1) (x : X) (ha : a ∈ Icc (0:ℝ) 1) :
    kinetic (x + (a-1) • free d x) ≤ kinetic x := by
  have e : ⟪x,free d x⟫_ℝ = ‖free d x‖^2 := by
    calc
      _ = ⟪free d x + ⟪d,x⟫_ℝ • d,free d x⟫_ℝ := by simp [free]
      _ = _ := by rw [inner_add_left,real_inner_smul_left,orth hd,real_inner_self_eq_norm_sq]; ring
  unfold kinetic
  rw [norm_add_sq_real,real_inner_smul_right,e,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show a^2 - 1 ≤ 0 by nlinarith [ha.1,ha.2])
    (sq_nonneg ‖free d x‖)]

theorem retime (hd : ⟪d,d⟫_ℝ = 1) (m : Motion (axial d f) Q V) (ha : 0 < a) (ht : a ≤ t)
    {L : Set ℝ} (hl : t ∈ L) (hb : kinetic (V 0) < b) :
    (Q 0, Q a + (⟪d,Q t⟫_ℝ - ⟪d,Q a⟫_ℝ) • d, b) ∈ possible (travel (axial d f) L) := by
  let w := (a/t-1) • free d (V 0)
  have h : Motion (axial d f) (fun r => Q r + r • w) (fun r => V r + w) := by
    constructor
    · exact fun r => by simpa using (m.position r).add ((hasDerivAt_id' r).smul_const w)
    · intro r
      simpa [axial,inner_add_right,real_inner_smul_right,w,orth hd] using (m.velocity r).add_const w
  have hp := ha.trans_le ht
  refine ⟨_,⟨_,_,t,h,hl,by simp,?_,rfl⟩,(slow hd (V 0)
    ⟨div_nonneg ha.le hp.le,(div_le_one hp).mpr ht⟩).trans_lt hb⟩
  have e : free d (Q t) = free d (Q a) + (t-a) • free d (V 0) := by
    rw [ballistic hd m t,ballistic hd m a]; module
  change Q t - ⟪d,Q t⟫_ℝ • d = Q a - ⟪d,Q a⟫_ℝ • d + (t-a) • free d (V 0) at e
  change Q t + t • w = Q a + (⟪d,Q t⟫_ℝ - ⟪d,Q a⟫_ℝ) • d
  rw [show t • w = (a-t) • free d (V 0) by
    dsimp [w]; rw [smul_smul,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one]]
  linear_combination (norm := module) e

assert_kernel_only orth
assert_kernel_only project
assert_kernel_only ballistic
assert_kernel_only slow
assert_kernel_only retime
end TetraStereo.Engine.RingSaddle.Passage.Cycles
end
