import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorShearLaw
import TetraStereo.Engine.RingRotorVolumeNorm

/-!
# Any missed force difference acts as a finite momentum translation
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ}

variable {P : X × X → X × X} {A : X → X} {h : ℝ}

open Endpoint


def Carries (P : X × X → X × X) (A : X → X) :=
  ∀ (z : X × X) (s : ℝ),
    P (z.1,z.2 + s • A z.1) = ((P z).1,(P z).2 + s • A (P z).1)

theorem across (hp : Differentiable ℝ P)
    (he : ∀ z : X × X, fderiv ℝ P z (0,A z.1) = (0,A (P z).1)) : Carries P A := by
  intro z s
  let u := fun t : ℝ => (z.1,z.2 + t • A z.1)
  have z0 : u 0 = z := by simp [u]
  have du (t : ℝ) : HasDerivAt u (0,A z.1) t := by
    simpa [u] using (hasDerivAt_const t z.1).prodMk
      (((hasDerivAt_id' t).smul_const (A z.1)).const_add z.2)
  have dp (t : ℝ) : HasDerivAt (P ∘ u) (0,A (P (u t)).1) t := by
    rw [← he (u t)]
    exact (hp _).hasFDerivAt.comp_hasDerivAt t (du t)
  have dx (t : ℝ) : HasDerivAt (fun r => (P (u r)).1) 0 t :=
    (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (dp t)
  have same (t : ℝ) : (P (u t)).1 = (P z).1 := by
    simpa only [z0] using is_const_of_deriv_eq_zero (fun r => (dx r).differentiableAt)
      (fun r => (dx r).deriv) t 0
  have dw (t : ℝ) : HasDerivAt (fun r => (P (u r)).2 - r • A (P z).1) 0 t := by
    have d : HasDerivAt (fun r => (P (u r)).2) (A (P (u t)).1) t :=
      (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (dp t)
    simpa [same] using d.sub ((hasDerivAt_id' t).smul_const (A (P z).1))
  refine Prod.ext (same s) (sub_eq_iff_eq_add.mp ?_)
  simpa only [z0,zero_smul,sub_zero] using is_const_of_deriv_eq_zero
    (fun r => (dw r).differentiableAt) (fun r => (dw r).deriv) s 0

theorem hidden_force [FiniteDimensional ℝ X] (hc : Complete F)
    (hf : ContDiff ℝ 1 F) (hu : Work F U) (hv : Work G V) (hl : h ∈ closure L)
    (ho : observation F L = observation G M) :
    Carries (hc.atTime h) (F-G) := by
  have hs := Census.symplectic hc hf hu h
  exact across hs.diff (vertical hs (hu.minus hv) (Census.launch_period hc hu hv hl ho))

assert_kernel_only across
assert_kernel_only hidden_force

end TetraStereo.Engine.RingSaddle.Passage
end
