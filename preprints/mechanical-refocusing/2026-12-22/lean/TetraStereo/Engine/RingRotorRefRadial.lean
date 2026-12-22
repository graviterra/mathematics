import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRadialEigen

/-!
# Detecting an odd leading force difference along each common linear eigenvector

The launch derivative follows a scalar impulse run backward from the sampled time.
The two impulse factors then multiply to a square, even at a refocusing time.
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology ContDiff PositionCLM
open Endpoint Refocus

open Radial

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h t s : ℝ} {hc : Complete F} {hg : Complete G}
  {x z : X} {y v : X × X} {m : ℕ} {A T : X →L[ℝ] X} {D : ℝ → X → X}


/-- A strip with one freely varying launch input determines the radial pairing
of any homogeneous odd-order force discrepancy, modulo a silent subspace.
The eigenvalue may have either sign, including zero. -/
theorem Refocus.Split.radial_zero (r : Split F U A T) {B S : X →L[ℝ] X} (g : Split G V B S)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (f0 : F 0 = 0) (g0 : G 0 = 0) (hl : h ∈ L) (hn : h ≠ 0)
    {m : ℕ} (hm : Even m) (_hp : 0 < m) (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s x, F (s • x) - G (s • x) - s^(m+1) • D s x ∈ quiet A T L)
    (dh : ∀ (s : ℝ) x, D 0 (s • x) = s^(m+1) • D 0 x)
    (hj : AtRest m (fderiv ℝ (posMap r.complete |h|)) (fderiv ℝ (posMap g.complete |h|)))
    (z : X) (w : ℝ) (ef : fderiv ℝ F 0 z = w • z) (eg : fderiv ℝ G 0 z = w • z)
    (hz : z ∈ (quiet A T L)ᗮ) : ⟪z,D 0 z⟫_ℝ = 0 := by
  obtain ⟨q,p,q0,p0,ms⟩ := linear_response (w • ContinuousLinearMap.id ℝ ℝ) (1:ℝ)
  have a : Motion (fun x => w*x) q p := ms
  let v := (q (|h|-0) • z,(-p (|h|-0)) • z)
  have e := Radial.integral_zero r g.complete af ag g0 hl hn hz hd he hj z v
  have c : (∫ t in (0:ℝ)..|h|, integrand r.complete g.complete D |h| z z v 0 t) =
      (∫ t in (0:ℝ)..|h|, q (|h|-t)^2 * p t^m) * (((m:ℝ)+1)*⟪z,D 0 z⟫_ℝ) := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t _
    have b : (fderiv ℝ (g.complete.atTime t) (0,0) v).1 = q (|h|-t) • z :=
      eigen_tangent g.complete ag g0 eg (a.reverse |h|) t
    simp only [integrand,zero_smul,zero_add,still g.complete g.regular g0,b,
      eigen_rest g.complete ag g0 eg a q0 p0,map_smul,homogeneous_deriv hd dh,
      eigen_output r.complete af r.work f0 ef a q0 p0,real_inner_smul_right]
    ring
  rw [c] at e
  have eq := (mul_eq_zero.mp e).resolve_left (Radial.positive (abs_pos.mpr hn) a p0 hm).ne'
  exact (mul_eq_zero.mp eq).resolve_left (by positivity)

assert_kernel_only Refocus.Split.radial_zero

end TetraStereo.Engine.RingSaddle.Passage
end

