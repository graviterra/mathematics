import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCentralVirial
import TetraStereo.Engine.RingRotorPairForce
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Every positive time identifies a singular Lennard–Jones pair

Use the relative displacement in coordinates with unit reduced mass.
The collision point is excluded. Neither the reference nor the competitor
has to admit a continuous extension of its potential to that point.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Punctured

open Set Filter
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {V : X → ℝ} {G : X → X} {x : X} {ε σ h : ℝ} {L M : Set ℝ}

theorem radial_work {f u : ℝ → ℝ} (hu : ∀ r > 0, HasDerivAt u (-f r) r) :
    WorkOn puncture (fun x : X => (f ‖x‖ / ‖x‖) • x) (fun x => u ‖x‖) := by
  intro x hx
  have hp := norm_pos_iff.mpr hx
  have d := (hasFDerivAt_id x).norm_sq.sqrt (pow_ne_zero 2 hp.ne')
  simp only [id_eq,Real.sqrt_sq (norm_nonneg _)] at d
  convert (hu ‖x‖ hp).comp_hasFDerivAt x d using 1
  apply ContinuousLinearMap.ext
  intro y
  simp
  field_simp

namespace LJ

def energy (ε σ : ℝ) (x : X) := PairForce.energy ε σ ‖x‖

def force (ε σ : ℝ) (x : X) := (PairForce.force ε σ ‖x‖ / ‖x‖) • x

theorem work (ε σ : ℝ) : WorkOn puncture (force ε σ : X → X) (energy ε σ) :=
  radial_work (fun _ ht => PairForce.energy_deriv ε σ ht)

theorem smooth (ε σ : ℝ) (hx : x ≠ 0) : ContDiffAt ℝ 2 (energy ε σ) x := by
  have d : ContDiffAt ℝ 2 (fun y : X => σ / ‖y‖) x :=
    contDiffAt_const.div (contDiffAt_norm ℝ hx) (norm_pos_iff.mpr hx).ne'
  exact contDiffAt_const.mul ((d.pow 12).sub (d.pow 6))

omit [InnerProductSpace ℝ X] in
theorem barrier (he : 0 < ε) (hs : 0 < σ) (B : ℝ) :
    ∃ a > (0:ℝ), ∀ x : X, x ≠ 0 → ‖x‖ ≤ a → B ≤ energy ε σ x := by
  let t := max (B/(4*ε) + 1) 1
  have ht : 1 ≤ t := le_max_right _ _
  have hp := zero_lt_one.trans_le ht
  refine ⟨σ/t,div_pos hs hp,fun x hx hr => ?_⟩
  have hx' := norm_pos_iff.mpr hx
  have lo : t ≤ σ / ‖x‖ := (le_div_iff₀ hx').mpr (by
    rw [mul_comm]; exact (le_div_iff₀ hp).mp hr)
  have hp' : t ≤ (σ/‖x‖)^6 :=
    lo.trans (le_self_pow₀ (ht.trans lo) (by decide))
  have hb : B/(4*ε) + 1 ≤ (σ/‖x‖)^6 := (le_max_left _ _).trans hp'
  rw [energy,PairForce.energy]
  apply (div_le_iff₀' (show 0 < 4*ε by positivity)).mp
  linarith only [hb,sq_nonneg ((σ/‖x‖)^6 - 1)]

theorem tail (he : 0 < ε) (hs : 0 < σ) (hx : σ < ‖x‖) :
    ‖force ε σ x‖ ≤ 72 * ε / σ := by
  have hp := hs.trans hx
  have hu : σ / ‖x‖ ≤ 1 := (div_le_one hp).mpr hx.le
  have hn := (div_pos hs hp).le
  have h : |2 * (σ/‖x‖)^12 - (σ/‖x‖)^6| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith only [pow_nonneg hn 6,pow_nonneg hn 12,
      pow_le_one₀ hn hu (n := 6),pow_le_one₀ hn hu (n := 12)]
  rw [force,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hp,div_mul_cancel₀ _ hp.ne',
    PairForce.force,abs_mul,abs_of_pos (show 0 < 24*ε/‖x‖ by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 24*ε/‖x‖)).trans ?_
  rw [show 24 * ε / ‖x‖ * 3 = 72 * ε / ‖x‖ by ring]
  exact div_le_div_of_nonneg_left (by positivity) hs hx.le

theorem core (he : 0 < ε) (hs : 0 < σ) : Core (force ε σ : X → X) (energy ε σ) :=
  ⟨work _ _,fun _ hx => smooth _ _ hx,barrier he hs,σ,_,fun _ hx => tail he hs hx⟩

/-- With t = (σ/r)^6 the virial minus twice the energy is
40 ε (t - 1/5)^2 - 8 ε / 5. -/
theorem floor (he : 0 < ε) (σ : ℝ) : Floor puncture (force ε σ : X → X) (energy ε σ) (8 * ε / 5) := by
  intro x hx
  have hp := norm_pos_iff.mpr hx
  rw [force,real_inner_smul_right,real_inner_self_eq_norm_sq,
    show PairForce.force ε σ ‖x‖ / ‖x‖ * ‖x‖^2 = PairForce.force ε σ ‖x‖ * ‖x‖ by
      field_simp,PairForce.force,energy,PairForce.energy]
  have k := mul_nonneg he.le (sq_nonneg ((σ/‖x‖)^6 - 1/5))
  rw [mul_right_comm (24*ε/‖x‖),div_mul_cancel₀ _ hp.ne']
  linarith only [k]

theorem recovers [FiniteDimensional ℝ X] (he : 0 < ε) (hs : 0 < σ)
    (hv : WorkOn puncture G V) (hh : 0 < h) (hl : h ∈ closure L)
    (ho : reports puncture (force ε σ) L = reports puncture G M) : ∀ x ≠ 0, force ε σ x = G x :=
  (core he hs).recovers (floor he σ) hv hh hl ho

end LJ

assert_kernel_only radial_work
assert_kernel_only LJ.work
assert_kernel_only LJ.smooth
assert_kernel_only LJ.barrier
assert_kernel_only LJ.tail
assert_kernel_only LJ.core
assert_kernel_only LJ.floor
assert_kernel_only LJ.recovers

end TetraStereo.Engine.RingSaddle.Passage.Punctured
end
