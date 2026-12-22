import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockCubic

/-!
# A coincidence of resting maps forces linear returns

Equality of the linear and radial cubic terms along a detector-visible
eigenaxis forces both scalar impulses to vanish at the candidate times.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology
open Endpoint Refocus

namespace Clock

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T P J : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {N : ℝ → X → X}
  {L M K : Set ℝ} {h t s k : ℝ} {x y z d : X}

open Radial MeasureTheory
variable {w j ρ : ℝ} {f g : ℝ → ℝ} {e : X}

variable [FiniteDimensional ℝ X]

def drift (hc : Complete F) (N : ℝ → X → X) (z : X) (a : Wave w) (t ρ : ℝ) :=
  a.C t * response hc N z z a.S t ρ - a.S t * response hc N z z a.C t ρ

theorem drift_cont (c : Cubic F P A T N) (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (z : X) (a : Wave w) (t : ℝ) : Continuous (drift hc N z a t) :=
  (continuous_const.mul (response_cont c hc af a.cs z z t)).sub
    (continuous_const.mul (response_cont c hc af a.cc z z t))

theorem drift_zero (c : Cubic F P A T N) (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (a : Wave w) (hz : P z = w • z) (t : ℝ) :
    drift hc N z a t 0 = -(3*t*a.S t + a.S t^2*a.C t)/8 * ⟪z,N 0 z⟫_ℝ := by
  rw [drift,response_zero c hc af a hz,response_zero c hc af a hz,
    ← mul_assoc,← mul_assoc,← sub_mul,
    show (fun u => a.C u * a.C u ^ 3) = (fun u => a.C u ^ 4) by funext u; ring,a.radial]

theorem position_exact (c : Cubic F P A T N) (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hw : Work F U) (a : Wave w) (hz : P z = w • z) (t ρ : ℝ) :
    ⟪z,(hc.atTime t (ρ • z,0)).1⟫_ℝ =
      a.C t * (ρ * ⟪z,z⟫_ℝ) + ρ^3 * drift hc N z a t ρ := by
  have n : Motion (fun x => w*x) a.C (fun t => w*a.S t) :=
    ⟨a.dC,fun u => (a.dS u).const_mul w⟩
  have p := balance c hc af hw a.motion hz z t ρ
  have q := balance c hc af hw n hz z t ρ
  rw [a.C0] at p
  rw [a.S0] at q
  rw [drift]
  linear_combination a.C t * p - a.S t * q - ⟪z,(hc.atTime t (ρ • z,0)).1⟫_ℝ * a.law t

theorem return_axis (c : Cubic F P A T N) (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hw : Work F U) (a : Wave w) (hz : P z = w • z) (hn : T z ≠ 0)
    (hs : 0 ≤ s) (hst : s < t)
    (eq : ∀ ρ : ℝ, (hc.atTime t (ρ • z,0)).1 = (hc.atTime s (ρ • z,0)).1) :
    a.S t = 0 ∧ a.S s = 0 := by
  have nh : ⟪z,N 0 z⟫_ℝ ≠ 0 := fun h => hn (c.strict z h)
  have ef : fderiv ℝ F 0 z = w • z := by rw [c.derivative af.contDiff,hz]
  have raylim (u : ℝ) : Tendsto (fun ρ => ray hc z ρ u) (𝓝[≠] 0) (𝓝 (a.C u • z)) := by
    rw [← eigen_rest hc af c.still ef a.motion a.S0 a.C0]
    have e : Continuous (fun ρ => ray hc z ρ u) :=
      (ray_cont hc af z).comp (continuous_id'.prodMk continuous_const)
    exact e.continuousWithinAt.tendsto
  have cs : a.C t = a.C s := by
    have nz : z ≠ 0 := by intro e; simp [e] at hn
    apply smul_left_injective ℝ nz
    refine tendsto_nhds_unique (raylim t) ((raylim s).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    apply smul_right_injective X (show ρ ≠ 0 from hρ)
    dsimp only
    rw [← ray_exact hc af c.still,← ray_exact hc af c.still]
    exact (eq ρ).symm
  have d : drift hc N z a t 0 = drift hc N z a s 0 := by
    have lim (u : ℝ) : Tendsto (drift hc N z a u) (𝓝[≠] 0) (𝓝 (drift hc N z a u 0)) :=
      (drift_cont c hc af z a u).continuousWithinAt.tendsto
    refine tendsto_nhds_unique (lim t) ((lim s).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have e := position_exact c hc af hw a hz t ρ
    rw [eq,cs,position_exact c hc af hw a hz,add_right_inj] at e
    exact mul_left_cancel₀ (pow_ne_zero 3 (show ρ ≠ 0 from hρ)) e
  rw [drift_zero c hc af a hz,drift_zero c hc af a hz] at d
  exact (a.returns hs hst cs (by linarith [mul_right_cancel₀ nh d])).2

assert_kernel_only drift
assert_kernel_only drift_cont
assert_kernel_only drift_zero
assert_kernel_only position_exact
assert_kernel_only return_axis

end Clock

end TetraStereo.Engine.RingSaddle.Passage
end
