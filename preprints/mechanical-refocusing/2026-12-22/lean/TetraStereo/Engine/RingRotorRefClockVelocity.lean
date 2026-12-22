import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockReturn
import TetraStereo.Engine.RingRotorRefClockCompare

/-!
# Velocity on a common return

The squared velocity measured on any active axis has a continuous
cubic scaling limit proportional to the squared duration. On a silent
axis orthogonal to the launch it vanishes identically.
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

def speedTerm (hc : Complete F) (z e : X) (t ρ : ℝ) :=
  ((ρ^3)⁻¹ * ⟪e,(hc.atTime t (ρ • z,0)).2⟫_ℝ)^2

theorem speed_limit_active (c : Cubic F P A T N) (hc : Complete F)
    (af : AnalyticOnNhd ℝ F univ) (hw : Work F U)
    (a : Wave w) (b : Wave j) (hz : P z = w • z) (he : P e = j • e)
    (ha : a.S t = 0) (hb : b.S t = 0) :
    Tendsto (speedTerm hc z e t) (𝓝[≠] 0)
      (𝓝 (t^2 * (Wave.factor w j * ⟪e,N 0 z⟫_ℝ)^2)) := by
  have h : Motion (fun x => j*x) b.C (fun u => j*b.S u) :=
    ⟨b.dC,fun u => (b.dS u).const_mul j⟩
  have cnt := response_cont c hc af b.cc z e t
  have lim := (cnt.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto.pow 2
  rw [response_zero c hc af a hz,a.harmonic b ha hb,mul_assoc,mul_pow] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have eq := balance c hc af hw h he z t ρ
  rw [hb,b.S0,mul_zero,zero_mul,zero_mul,zero_add,zero_sub] at eq
  have sq := b.law t
  simp only [hb,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at sq
  dsimp only [speedTerm]
  have nz := pow_ne_zero 3 (show ρ ≠ 0 from hρ)
  have eq' := congrArg (fun p : ℝ => ((ρ^3)⁻¹ * p)^2) eq
  simpa only [inv_mul_cancel_left₀ nz,mul_neg,neg_sq,mul_pow,sq,one_mul] using eq'.symm

theorem speed_silent (c : Cubic F P A T N) (r : Split F U A T)
    (he : P e = j • e) (ht : T e = 0) (ho : ⟪e,z⟫_ℝ = 0) (t ρ : ℝ) :
    speedTerm r.complete z e t ρ = 0 := by
  have eq (x) : ⟪e,F x⟫_ℝ = j * ⟪e,x⟫_ℝ := by
    rw [r.project _ ht,← c.agrees _ ht,he,real_inner_smul_left]
  have m := project_motion (r.complete.run (ρ • z,0)) eq
  have n : Motion (fun x => j*x) (fun _ => 0) (fun _ => 0) :=
    ⟨fun u => hasDerivAt_const u _,fun u => by rw [mul_zero]; exact hasDerivAt_const u _⟩
  have e' := (m.unique (by fun_prop) n (by simp [r.complete.start,real_inner_smul_right,ho])
    (by simp [r.complete.start]) t).2
  rw [speedTerm,Complete.atTime,e',mul_zero]
  norm_num

theorem remains_visible (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hz : z ∈ (quiet A T L)ᗮ) (t ρ : ℝ) :
    (r.complete.atTime t (ρ • z,0)).2 ∈ (quiet A T L)ᗮ := by
  let W := quiet A T L
  have hz' : W.starProjection (ρ • z) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff W).mpr (Wᗮ.smul_mem _ hz)
  have m := r.complete.run (ρ • z,0)
  have proj := r.outside_motion hl hn (G := F) (fun x => by simp) m
  have eq := (proj.unique r.regular m
    (by rw [Function.comp_apply,r.complete.start,outside_apply,hz',sub_zero])
    (by rw [Function.comp_apply,r.complete.start,map_zero]) t).2
  rw [Function.comp_apply,outside_apply,sub_eq_self] at eq
  exact (Submodule.starProjection_apply_eq_zero_iff W).mp eq

assert_kernel_only speedTerm
assert_kernel_only speed_limit_active
assert_kernel_only speed_silent
assert_kernel_only remains_visible

end Clock

end TetraStereo.Engine.RingSaddle.Passage
end
