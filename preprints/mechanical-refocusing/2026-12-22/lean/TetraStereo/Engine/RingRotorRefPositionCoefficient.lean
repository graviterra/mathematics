import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionThird
import TetraStereo.Engine.RingRotorRefSmoothFlow
import TetraStereo.Engine.RingRotorRefSmoothTest

/-!
# A single leading force coefficient from positions alone
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology ContDiff
open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h t : ℝ} {hc : Complete F} {hg : Complete G}
  {x y p d : X} {z : X × X} {n : ℕ}
  {A T P H K S : X →L[ℝ] X} {M N : ℝ → X → X}
  {Q R : X × X → X}

/-- A coefficient of force through degree five is invisible everywhere
if the two position tests cannot distinguish it at the origin. -/
theorem Cubic.position_coefficient (c : Cubic F P A T N)
    (r : Split F U A T) (af : AnalyticOnNhd ℝ F univ)
    (hg : Complete G) (ag : AnalyticOnNhd ℝ G univ) (hG : Work G V)
    (hg₀ : G 0 = 0) (ho : ∀ x, F (-x) = -F x)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, SamePositions (posMap r.complete |t|) (posMap hg |t|))
    {D : ℝ → X → X} {m : ℕ} (hm : m ≤ 4) (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s x, F (s • x) - G (s • x) - s^(m+1) • D s x ∈ quiet A T L)
    (x : X) : D 0 x ∈ quiet A T L := by
  apply c.quiet_derivatives r af
  intro t ht Q
  have e : Position.Remainder Q F G m D := by
    intro s y z
    have q := r.quiet_vertical hl hn (he s y) ht z
    rw [← velocity_observe r.complete r.regular] at q
    simpa only [Q,posMap,velocityDerivative,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply,Prod.smul_mk,Prod.mk_sub_mk,smul_zero,sub_zero] using q
  have a : ContDiff ℝ ∞ Q := (posMap_analytic r.complete af _).contDiff
  have eq := e.tests af ag r.work hG hg₀ (hj t ht) hd hm
  have first := eq.first a hd e (c.still.trans hg₀.symm) x
  exact ⟨first,eq.third a hd (position_second_zero r.complete af ho |t|)
    (position_surjective r.complete af |t|) x first⟩

assert_kernel_only Cubic.position_coefficient

end TetraStereo.Engine.RingSaddle.Passage
end
