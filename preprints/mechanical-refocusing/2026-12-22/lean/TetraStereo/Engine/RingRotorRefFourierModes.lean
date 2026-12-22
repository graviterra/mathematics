import TetraStereo.Engine.RingRotorRefFourierAverages

/-!
# The four-mode launch and the transverse projection
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {P : X →L[ℝ] X} {C : X × X → X × X} {N : ℝ → X → X}
  {h : ℝ}

open Census

variable {a : X} {b : X →L[ℝ] ℝ} {V : ℝ → (X × X) →L[ℝ] X × X}
  {g : X → X}

def orbit (a : X) (θ : ℝ) : X × X := (cos θ • a, (-4*sin θ) • a)

structure LinearFlow (P : X →L[ℝ] X) (V : ℝ → (X × X) →L[ℝ] X × X) : Prop where
  cont : Continuous V
  start : ∀ z, V 0 z = z
  motion : ∀ z, Motion P (fun t => (V t z).1) (fun t => (V t z).2)

namespace LinearFlow

omit [FiniteDimensional ℝ X] in
theorem four (u : LinearFlow P V) (ha : P a = (-16:ℝ) • a) (x p t : ℝ) :
    V t (x • a,p • a) =
      (Spring.position 4 x p t • a,Spring.velocity 4 x p t • a) := by
  have m := Radial.eigen_motion (w := -((4:ℝ)^2)) (z := a) (A := P)
    (by rw [ha]; norm_num) (Spring.motion (by norm_num : (4:ℝ) ≠ 0) x p)
  have h := (u.motion (x • a,p • a)).unique P.contDiff m (by simp [u.start,Spring.position])
    (by simp [u.start,Spring.velocity]) t
  exact Prod.ext h.1 h.2

omit [FiniteDimensional ℝ X] in
theorem launch (u : LinearFlow P V) (ha : P a = (-16:ℝ) • a) (x t : ℝ) :
    (V t (orbit a x)).1 = cos (4*t+x) • a := by
  unfold orbit
  rw [u.four ha]
  simp only [Spring.position,cos_add]
  congr 1
  ring

omit [FiniteDimensional ℝ X] in
theorem impulse (u : LinearFlow P V) (hb : ∀ x, b (P x) = -25*b x) (t : ℝ) (d : X) :
    b (V t (0,d)).1 = b d/5*sin (5*t) ∧ b (V t (0,d)).2 = b d*cos (5*t) := by
  let y := ((0:X),d)
  have m : Motion (Spring.force 5) (fun t => b (V t y).1) (fun t => b (V t y).2) := by
    refine ⟨fun s => b.hasFDerivAt.comp_hasDerivAt s ((u.motion y).position s),fun s => ?_⟩
    have e := b.hasFDerivAt.comp_hasDerivAt s ((u.motion y).velocity s)
    rw [hb] at e
    norm_num [Spring.force] at e ⊢
    exact e
  have e := m.unique (Spring.smooth 5) (Spring.motion (by norm_num : (5:ℝ) ≠ 0) 0 (b d))
    (by simp [y,u.start,Spring.position]) (by simp [y,u.start,Spring.velocity]) t
  simpa [y,Spring.position,Spring.velocity] using e

theorem cubic (u : LinearFlow P V) (ha : P a = (-16:ℝ) • a)
    (gc : ∀ s : ℝ, g (s • a) = (-4*s^3) • a)
    (e : ∀ z, C z = ∫ t in (0:ℝ)..2*π, V (2*π-t) (0,g (V t z).1)) (x : ℝ) :
    C (orbit a x) = ((-3*π/4*sin x) • a,(-3*π*cos x) • a) := by
  let f := fun t => sin (4*t) * cos (4*t+x)^3
  let r := fun t => -4*cos (4*t) * cos (4*t+x)^3
  have eq (t : ℝ) : V (2*π-t) (0,g (V t (orbit a x)).1) = (f t • a,r t • a) := by
    rw [u.launch ha,gc,show (0:X) = (0:ℝ) • a from (zero_smul _ _).symm,u.four ha]
    have hx : 4*(2*π-t) = -(4*t) + (4:ℕ)*(2*π) := by norm_num; ring
    simp only [Spring.position,Spring.velocity,hx,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi,
      sin_neg,cos_neg,zero_mul,neg_zero,zero_add,f,r]
    congr 2 <;> ring
  have ct : Continuous (fun t => (f t • a,r t • a)) := by unfold f r; fun_prop
  rw [e]
  simp only [eq]
  apply Prod.ext
  · rw [show (∫ t in (0:ℝ)..2*π, (f t • a,r t • a)).1 = ∫ t in (0:ℝ)..2*π, f t • a
      from ((ContinuousLinearMap.fst ℝ X X).intervalIntegral_comp_comm
        (ct.intervalIntegrable _ _)).symm,intervalIntegral.integral_smul_const]
    unfold f
    rw [(Avg.cubic_q x).val]
    congr 1; ring
  · rw [show (∫ t in (0:ℝ)..2*π, (f t • a,r t • a)).2 = ∫ t in (0:ℝ)..2*π, r t • a
      from ((ContinuousLinearMap.snd ℝ X X).intervalIntegral_comp_comm
        (ct.intervalIntegrable _ _)).symm,intervalIntegral.integral_smul_const]
    unfold r
    rw [(Avg.cubic_v x).val]
    congr 1; ring

assert_kernel_only cubic


def qObs (b : X →L[ℝ] ℝ) := b.comp (ContinuousLinearMap.fst ℝ X X)
def vObs (b : X →L[ℝ] ℝ) := b.comp (ContinuousLinearMap.snd ℝ X X)

theorem transverse (u : LinearFlow P V) (ha : P a = (-16:ℝ) • a)
    (hb : ∀ x, b (P x) = -25*b x)
    (hg : ContDiff ℝ 1 g) (dg : ∀ (s : ℝ) d, b (fderiv ℝ g (s • a) d) = -12*s^2*b d)
    (hc : Differentiable ℝ C)
    (e : ∀ z, C z = ∫ t in (0:ℝ)..2*π, V (2*π-t) (0,g (V t z).1))
    (x : ℝ) (d : X) :
    b (fderiv ℝ C (orbit a x) (0,d)).1 = 6*π/25*b d ∧
    b (fderiv ℝ C (orbit a x) (0,d)).2 = 0 := by
  let k := fun t => fderiv ℝ g (V t (orbit a x)).1 (V t (0,d)).1
  let r := fun t => V (2*π-t) (0,k t)
  have ct : Continuous k :=
    ((hg.continuous_fderiv one_ne_zero).comp (u.cont.clm_apply continuous_const).fst).clm_apply
      (u.cont.clm_apply continuous_const).fst
  have cr : Continuous r := (u.cont.comp (continuous_const.sub continuous_id')).clm_apply
    (continuous_const.prodMk ct)
  have l : IntervalIntegrable r MeasureTheory.volume 0 (2*π) := cr.intervalIntegrable 0 (2*π)
  have bk (t : ℝ) : b (k t) = -12*cos (4*t+x)^2*(b d/5*sin (5*t)) := by
    unfold k
    rw [u.launch ha,dg,(u.impulse hb t d).1]
  have ht (t : ℝ) : 5*(2*π-t) = -(5*t) + (5:ℕ)*(2*π) := by norm_num; ring
  have pq (t : ℝ) : qObs b (r t) = (12/25*sin (5*t)^2*cos (4*t+x)^2)*b d := by
    change b (V (2*π-t) (0,k t)).1 = _
    rw [(u.impulse hb _ _).1,bk,ht,sin_add_nat_mul_two_pi,sin_neg]
    ring
  have pv (t : ℝ) : vObs b (r t) = (-12/5*sin (5*t)*cos (5*t)*cos (4*t+x)^2)*b d := by
    change b (V (2*π-t) (0,k t)).2 = _
    rw [(u.impulse hb _ _).2,bk,ht,cos_add_nat_mul_two_pi,cos_neg]
    ring
  have r0 := cubic_deriv u.cont hg (by positivity : (0:ℝ) ≤ 2*π) hc e (orbit a x) (0,d)
  rw [r0]
  change qObs b (∫ t in (0:ℝ)..2*π, r t) = _ ∧ vObs b (∫ t in (0:ℝ)..2*π, r t) = _
  rw [← (qObs b).intervalIntegral_comp_comm l, ← (vObs b).intervalIntegral_comp_comm l]
  simp only [pq,pv,intervalIntegral.integral_mul_const,(Avg.mixed_q x).val,(Avg.mixed_v x).val]
  constructor <;> ring

assert_kernel_only transverse
end LinearFlow
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
