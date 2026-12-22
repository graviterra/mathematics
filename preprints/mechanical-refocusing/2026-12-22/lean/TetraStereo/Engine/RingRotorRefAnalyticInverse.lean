import TetraStereo.KernelOnly
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# An analytic implicit equation with a vanishing time factor

Center the nonlinearity before taking the residual. This gives the
identity as derivative on the product of time and path space.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.AnalyticFlow

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a : D}

theorem of_residual {R : E → E} {g : D → E} (hg : ContinuousAt g a)
    (hr : AnalyticAt ℝ R (g a))
    (hd : HasFDerivAt R (ContinuousLinearMap.id ℝ E) (g a))
    (hc : AnalyticAt ℝ (R ∘ g) a) : AnalyticAt ℝ g a := by
  let i := ContinuousLinearEquiv.refl ℝ E
  have hs : HasStrictFDerivAt R i.toContinuousLinearMap (g a) := by
    have h := hr.hasStrictFDerivAt
    rw [hd.fderiv] at h
    exact h
  let e := hs.toOpenPartialHomeomorph R
  have he : AnalyticAt ℝ e.symm (R (g a)) :=
    e.analyticAt_symm' (i := i) hs.mem_toOpenPartialHomeomorph_source hr hd.fderiv
  exact (he.comp (f := R ∘ g) (x := a) hc).congr (hg.eventually hs.eventually_left_inverse)

omit [CompleteSpace E] in
theorem centered_derivative {A : E → E} {y : E} (ha : AnalyticAt ℝ A y) :
    HasFDerivAt (fun z : ℝ × E => (z.1, z.2 - z.1 • (A z.2 - A y)))
      (ContinuousLinearMap.id ℝ (ℝ × E)) (0,y) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0:ℝ),y)))
  have k := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0:ℝ),y)))
  have d := (ha.differentiableAt.hasFDerivAt.comp ((0:ℝ),y) k).sub_const (A y)
  convert h.prodMk (k.sub (h.smul d)) using 1
  apply ContinuousLinearMap.ext
  intro z
  simp

/-- A continuous solution of `g = b + t • A(g)` is analytic near any
zero of `t` where the data and the nonlinearity are analytic. -/
theorem fixed {g b : D → E} {t : D → ℝ} {A : E → E}
    (hg : ContinuousAt g a) (hb : AnalyticAt ℝ b a) (ht : AnalyticAt ℝ t a)
    (h0 : t a = 0) (ha : AnalyticAt ℝ A (g a))
    (he : ∀ x, g x = b x + t x • A (g x)) : AnalyticAt ℝ g a := by
  let R := fun z : ℝ × E => (z.1, z.2 - z.1 • (A z.2 - A (g a)))
  let w := fun x => (t x,g x)
  have hw : AnalyticAt ℝ w a := by
    refine of_residual (R := R) (ht.continuousAt.prodMk hg) ?_ ?_ ?_
    · exact analyticAt_fst.prod (analyticAt_snd.sub
        (analyticAt_fst.smul ((ha.comp (f := @Prod.snd ℝ E) (x := w a) analyticAt_snd).sub analyticAt_const)))
    · change HasFDerivAt R _ (t a,g a)
      rw [h0]
      exact centered_derivative ha
    · have eq : R ∘ w = fun x => (t x,b x + t x • A (g a)) := by
        funext x
        refine Prod.ext rfl ?_
        change g x - t x • (A (g x) - A (g a)) = b x + t x • A (g a)
        rw [smul_sub, sub_sub_eq_add_sub, add_sub_right_comm, sub_eq_iff_eq_add.mpr (he x)]
      rw [eq]
      exact ht.prod (hb.add (ht.smul analyticAt_const))
  exact analyticAt_snd.comp hw

assert_kernel_only of_residual
assert_kernel_only centered_derivative
assert_kernel_only fixed

end TetraStereo.Engine.RingSaddle.Passage.AnalyticFlow
end
