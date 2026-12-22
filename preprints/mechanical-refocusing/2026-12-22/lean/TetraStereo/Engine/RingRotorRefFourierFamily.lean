import TetraStereo.Engine.RingRotorRefFourierMoment

/-!
# Two explicit signals for every balanced moment exchange
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

open Endpoint Refocus MassCycle MassCycle.Square Sharp

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {y : Y} {p q : RingData} {r n : ℕ}

open Half
omit [FiniteDimensional ℝ Y] in
theorem step_twice {z : Positions 4 Y × Positions 4 Y} (hz : mean Y z.2 = 0) :
    (step Y).comp (step Y) z = z := by
  rw [ContinuousLinearMap.comp_apply]
  have hf (x : Positions 4 Y) : Half.flip Y (Half.flip Y x) = x := by
    apply PiLp.ext
    intro i
    simp only [flip_apply,sub_sub_cancel]
  have hm : mean Y (Half.flip Y z.2) = 0 := by
    rw [← hz]
    apply PiLp.ext
    intro i
    simp only [mean_apply,flip_apply,sub_zero,sub_self,show (1:ZMod 4)-2 = 3 by decide,
      show (1:ZMod 4)-3 = 2 by decide]
    congr 1
    abel
  rw [step_eq z,step_apply,hz,smul_zero,add_zero,hm,smul_zero,add_zero,hf,hf]


theorem complete_P : Complete (P Y) := by
  rw [P,Exchange.near_field]
  exact Square.complete pythagorean

theorem phase_P : complete_P.atTime (2*π) = ⇑((step Y).comp (step Y)) := by
  have a (H : Positions 4 Y → Positions 4 Y) (c : Complete H)
      (e : H = Square.field pythagorean) : c.atTime π = ⇑(step Y) := by
    subst H; exact Half.phase
  have e := a (P Y) complete_P Exchange.near_field
  funext z
  rw [two_mul,Complete.at_add _ (P Y).contDiff,e]
  rfl

theorem near_P (p : RingData) : fderiv ℝ (Sharp.force p) 0 = P Y := by
  have h := jet_fderiv_eq (n := 0) (f := Sharp.force p) (g := P Y) (fun i hi =>
    analytic_jet_eq_of_isBigO (analytic p) (fun _ _ => (P Y).analyticAt _)
      (third_order p) i (by omega)) 0 le_rfl
  simpa only [iteratedFDeriv_zero_apply,(P Y).hasFDerivAt.fderiv] using
    congrArg (fun B : (Positions 4 Y) [×0]→L[ℝ] (Positions 4 Y →L[ℝ] Positions 4 Y) => B 0) h

private theorem restrict_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X → X} (h : ContDiff ℝ 1 (Function.uncurry f)) : ContDiff ℝ 1 (f 0) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem observable (hy : ‖y‖ = 1) (a : Agree n p q) (b : Balanced n p q) :
    Reading ((spec p).atTime (2*π)) ((spec q).atTime (2*π)) (A y) (obs y) (n+1)
      (alpha p q n) := by
  have l := (spec p).atTime_sub_isBigO complete_P (regular p) (P Y).contDiff
    (stationary p) (map_zero _) (third_order p) (by positivity : (0:ℝ) ≤ 2*π)
  rw [phase_P] at l
  have e : obs y (alpha p q n • B y) = alpha p q n := by
    rw [map_smul,obs_B hy,smul_eq_mul,mul_one]
  rw [← e]
  refine reading (spec p) (spec q) (analytic p) (analytic q) (stationary p) (near_P p)
    complete_P phase_P ?_ ?_ ?_ (N_smooth p) (N_expand p) (four y) (five y)
    ?_ ?_ ?_ ?_ l (by omega) ?_
  · intro t
    exact step_twice (z := orbit (A y) t) (by simp [orbit,centered])
  · intro z
    exact step_twice (z := ((0:Positions 4 Y),Sharp.force p z.1 - Sharp.force q z.1)) (by simp [mean_zero])
  · intro z
    exact step_twice (z := Fourier.flip (Positions 4 Y) ((spec p).atTime (2*π) z - (spec q).atTime (2*π) z)) (by simp only [flip_eq,Prod.snd_sub,map_neg,map_sub,conserved_mean,
      sub_self])
  · rw [N_cubic]; exact gc hy
  · have u := restrict_zero (f := N (Y := Y) p) (N_smooth p)
    rw [N_cubic] at u ⊢
    exact dg hy (u.differentiable one_ne_zero)
  · rw [show 2*(n+1)+1 = 2*n+3 by omega]
    exact Sharp.contact a
  · rw [show 2*(n+1)+3 = 2*n+5 by omega]
    exact phase_bound a b
  · rw [show 2*(n+1)+1 = 2*n+3 by omega]
    exact delta_scaled hy a b

theorem family (hy : ‖y‖ = 1) (g : Grids r) (hr : 1 ≤ r) :
    let t := alpha (first g) (second g) (2*r-1)
    t ≠ 0 ∧ entry (2*r) t ≠ 0 ∧ rest (2*r) t ≠ 0 ∧
    Reading ((spec (first g)).atTime (2*π)) ((spec (second g)).atTime (2*π))
      (A y) (obs y) (2*r) t := by
  have h := alpha_ne (disagree g)
  have a := observable hy (agree g) (balanced g)
  rw [show 2*r-1+1 = 2*r by omega] at a
  exact ⟨h,entry_ne r h,rest_ne _ h,a⟩

assert_kernel_only observable
assert_kernel_only family
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
