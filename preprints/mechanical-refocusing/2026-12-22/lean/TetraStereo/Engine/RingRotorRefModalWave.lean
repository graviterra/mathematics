import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalSine

/-! # Comparison estimates for scalar variational modes -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {m : ℕ} {S C R B : ℝ → ℝ} {w l a b Ω : ℝ}
open Real

theorem oscillatory (q : Motion (fun x => w*x) S C) (s0 : S 0 = 0)
    (c0 : C 0 = 1) (ha : 0 < a) (hw : w = -a^2) (t : ℝ) :
    S t = sin (a*t) / a ∧ C t = cos (a*t) := by
  have d (x : ℝ) : HasDerivAt (fun u => a*u) a x := by
    simpa using (hasDerivAt_id' x).const_mul a
  have p : Motion (fun x => w*x) (fun u => sin (a*u) / a) (fun u => cos (a*u)) := by
    constructor
    · intro x
      convert (d x).sin.div_const a using 1
      field_simp
    · intro x
      convert (d x).cos using 1
      rw [hw]
      field_simp
  exact q.unique (by fun_prop) p (by simp [s0]) (by simp [c0]) t

theorem growing (q : Motion (fun x => w*x) S C) (s0 : S 0 = 0)
    (c0 : C 0 = 1) (hw : 0 ≤ w) (ht : 0 ≤ t) : t ≤ S t ∧ 1 ≤ C t := by
  rcases hw.eq_or_lt with h|h
  · have p : Motion (fun x => w*x) (fun u => u) (fun _ => (1:ℝ)) := by
      exact ⟨hasDerivAt_id',fun x => by simpa [← h] using hasDerivAt_const x (1:ℝ)⟩
    have eq := q.unique (by fun_prop) p s0 c0 t
    exact ⟨eq.1.ge,eq.2.ge⟩
  let k := √w
  have hk : 0 < k := sqrt_pos.mpr h
  have hsq : k^2 = w := sq_sqrt hw
  have d (x : ℝ) : HasDerivAt (fun u => k*u) k x := by
    simpa using (hasDerivAt_id' x).const_mul k
  have p : Motion (fun x => w*x) (fun u => sinh (k*u) / k) (fun u => cosh (k*u)) := by
    constructor
    · intro x
      convert (d x).sinh.div_const k using 1
      field_simp
    · intro x
      convert (d x).cosh using 1
      rw [← hsq]
      field_simp
  obtain ⟨hs,hc⟩ := q.unique (by fun_prop) p (by simp [s0]) (by simp [c0]) t
  rw [hs,hc]
  exact ⟨(le_div_iff₀ hk).mpr ((mul_comm _ _).trans_le
    (self_le_sinh_iff.mpr (mul_nonneg hk.le ht))),one_le_cosh _⟩

theorem cosine_floor (q : Motion (fun x => w*x) S C) (s0 : S 0 = 0)
    (c0 : C 0 = 1) (hw : -Ω^2 ≤ w) (ht : 0 ≤ t) :
    1 - Ω^2*t^2/2 ≤ C t := by
  rcases le_or_gt 0 w with hz|hz
  · exact (sub_le_self _ (by positivity)).trans (growing q s0 c0 hz ht).2
  have hs : (√(-w))^2 = -w := sq_sqrt (by linarith)
  rw [(oscillatory q s0 c0 (sqrt_pos.mpr (neg_pos.mpr hz)) (by rw [hs,neg_neg]) t).2]
  refine le_trans ?_ one_sub_sq_div_two_le_cos
  rw [mul_pow,hs]
  gcongr
  linarith

assert_kernel_only oscillatory
assert_kernel_only growing
assert_kernel_only cosine_floor
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
