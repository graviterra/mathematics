import TetraStereo.Engine.RingRotorRefForm
import TetraStereo.Engine.RingRotorCensusSymplectic
import TetraStereo.Engine.RingRotorRefAnalyticNetwork
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two identities visible in a position jet

The generator intertwines with the time map. Projecting this relation to
position recovers final velocity from the position derivative, so the
canonical form uses just two position derivatives. Along a vertical line
the derivative of the Newton field is constant. Differentiating the form
on that line therefore uses only one more position derivative.
-/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace ContDiff

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private theorem apply_fixed {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : ℝ → E →L[ℝ] Y} {D : E →L[ℝ] Y}
    (h : HasDerivAt A D 0) (w : E) : HasDerivAt (fun s => A s w) (D w) 0 := by
  simpa using h.clm_apply (hasDerivAt_const (0 : ℝ) w)

private theorem jetOmega_vertical
    {J : ℝ → X × X →L[ℝ] X} {B : ℝ → X × X →L[ℝ] X × X →L[ℝ] X}
    {C : X × X →L[ℝ] X × X →L[ℝ] X × X →L[ℝ] X} {W : ℝ → X × X}
    {Xu Xv u v : X × X}
    (dJ : HasDerivAt J (B 0 v) 0) (dB : HasDerivAt B (C v) 0)
    (dW : HasDerivAt W Xv 0) :
    HasDerivAt (fun s => jetOmega (J s) (B s) (W s) Xu Xv u v)
      (jetDOmega (J 0) (B 0) C (W 0) Xu Xv u v) 0 := by
  have dj := apply_fixed dJ
  have dn (Xw w : X × X) :
      HasDerivAt (fun s => jetN (J s) (B s) (W s) Xw w)
        (jetT (B 0) C (W 0) Xw Xv w v) 0 := by
    have db := apply_fixed (E := X × X) (Y := X × X →L[ℝ] X) (A := B) (D := C v) dB w
    exact (db.clm_apply dW).add (dj Xw)
  convert ((dj u).inner ℝ (dn Xv v)).sub ((dj v).inner ℝ (dn Xu u)) using 1
  unfold jetDOmega
  abel

variable [FiniteDimensional ℝ X] {F : X → X} {U : X → ℝ}

/-- The canonical form of every pair of launch increments can be evaluated
from the sampled position and the Newton generator at launch. -/
theorem jetOmega_flow (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (hw : Work F U)
    (t : ℝ) (z u v : X × X) :
    let Q := fun y : X × X => (hc.atTime t y).1
    jetOmega (fderiv ℝ Q z) (fderiv ℝ (fderiv ℝ Q) z) (Flight.field F z)
      (u.2, fderiv ℝ F z.1 u.1) (v.2, fderiv ℝ F z.1 v.1) u v = Endpoint.omega u v := by
  intro Q
  have hs := Census.symplectic hc af.contDiff hw t
  have hg := Census.generated hc af.contDiff t
  have dq (y w : X × X) : fderiv ℝ Q y w = (fderiv ℝ (hc.atTime t) y w).1 :=
    DFunLike.congr_fun (hs.diff y).hasFDerivAt.fst.fderiv w
  have mom : (fun y => fderiv ℝ Q y (Flight.field F y)) = fun y => (hc.atTime t y).2 :=
    funext fun y => (dq y _).trans (congrArg Prod.fst (hg.intertwine hs.diff y))
  have hq : ContDiff ℝ ∞ Q := (hc.analytic_atTime af t).contDiff.fst
  have hj := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hq).2).1
  have hf : ContDiff ℝ 1 F := af.contDiff
  have hx : ContDiff ℝ 1 (Flight.field F) := by unfold Flight.field; fun_prop
  have dp := (hj z).hasFDerivAt.clm_apply (hx.differentiable one_ne_zero z).hasFDerivAt
  rw [mom] at dp
  have dn (w : X × X) :
      jetN (fderiv ℝ Q z) (fderiv ℝ (fderiv ℝ Q) z) (Flight.field F z)
        (w.2, fderiv ℝ F z.1 w.1) w = (fderiv ℝ (hc.atTime t) z w).2 := by
    have e := DFunLike.congr_fun (dp.unique (hs.diff z).hasFDerivAt.snd) w
    change fderiv ℝ Q z (fderiv ℝ (Flight.field F) z w) +
      fderiv ℝ (fderiv ℝ Q) z w (Flight.field F z) = _ at e
    rw [Census.linear_field hf, add_comm] at e
    exact e
  rw [jetOmega, dn, dn, dq, dq]
  exact hs.form z u v

/-- The vertical derivative of the canonical form vanishes, including
at a launch where the position projection has singular velocity block. -/
theorem jetDOmega_flow (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (hw : Work F U)
    (t : ℝ) (z u : X × X) (d : X) :
    let Q := fun y : X × X => (hc.atTime t y).1
    jetDOmega (fderiv ℝ Q z) (fderiv ℝ (fderiv ℝ Q) z)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) z) (Flight.field F z)
      (u.2, fderiv ℝ F z.1 u.1) (d, 0) u (0, d) = 0 := by
  intro Q
  let y := fun s : ℝ => (z.1, z.2 + s • d)
  have h₀ : y 0 = z := by simp [y]
  have dv : HasDerivAt (fun s : ℝ => z.2 + s • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add z.2
  have dy : HasDerivAt y (0, d) 0 := (hasDerivAt_const (0 : ℝ) z.1).prodMk dv
  have dw : HasDerivAt (fun s => Flight.field F (y s)) (d, 0) 0 :=
    dv.prodMk (hasDerivAt_const (0 : ℝ) (F z.1))
  have hq : ContDiff ℝ ∞ Q := (hc.analytic_atTime af t).contDiff.fst
  obtain ⟨hj, hb⟩ := contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp hq).2
  have db := (contDiff_infty_iff_fderiv.mp hb).1
  have he := jetOmega_vertical (J := fun s => fderiv ℝ Q (y s))
    (B := fun s => fderiv ℝ (fderiv ℝ Q) (y s))
    (C := fderiv ℝ (fderiv ℝ (fderiv ℝ Q)) (y 0))
    (Xu := (u.2, fderiv ℝ F z.1 u.1)) (u := u) (v := (0,d))
    ((hj (y 0)).hasFDerivAt.comp_hasDerivAt 0 dy)
    ((db (y 0)).hasFDerivAt.comp_hasDerivAt 0 dy) dw
  have hcst : (fun s => jetOmega (fderiv ℝ Q (y s)) (fderiv ℝ (fderiv ℝ Q) (y s))
      (Flight.field F (y s)) (u.2, fderiv ℝ F z.1 u.1) (d, 0) u (0, d)) =
      fun _ => Endpoint.omega u (0, d) := by
    funext s
    simpa only [Q, y, map_zero] using jetOmega_flow hc af hw t (y s) u (0, d)
  rw [hcst] at he
  simpa only [h₀] using he.unique (hasDerivAt_const (0 : ℝ) _)

assert_kernel_only jetOmega_flow
assert_kernel_only jetDOmega_flow

end TetraStereo.Engine.RingSaddle.Passage
end
