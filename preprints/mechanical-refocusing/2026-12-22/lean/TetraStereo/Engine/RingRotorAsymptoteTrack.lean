import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptoteComplete

/-!
# The uniform error in the large-velocity expansion on a finite time interval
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
variable {A T : X →L[ℝ] X} {h s b K σ : ℝ} {p d : X}


variable {w u : ℝ → X}


def liftLinear (A : X →L[ℝ] X) : X × X →L[ℝ] X × X :=
  (ContinuousLinearMap.snd ℝ X X).prod (A.comp (ContinuousLinearMap.fst ℝ X X))

theorem linear_response [FiniteDimensional ℝ X] (A : X →L[ℝ] X) (d : X) :
    ∃ w u, w 0 = (0:X) ∧ u 0 = d ∧ Motion A w u := by
  obtain ⟨f,hf,hg⟩ := variation (continuous_const (y := liftLinear A)) (0,d)
  exact ⟨fun t => (f t).1,fun t => (f t).2,congrArg Prod.fst hf,congrArg Prod.snd hf,
    fun t => (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (hg t),
    fun t => (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (hg t)⟩

/-- The bound is uniform in the launch multiplier, and holds also
when the launch is directed against the chosen velocity. -/
theorem Offset.tracks (o : Offset F A b) (mw : Motion A w u) (hw : w 0 = 0) (x p : X) (h : ℝ) :
    ∃ C : ℝ, ∀ s : ℝ, ∀ q v, Motion F q v → q 0 = x → v 0 = p + s • u 0 →
      ∀ t ∈ Icc 0 h, ‖q t - s • w t‖ ≤ C := by
  let L := liftLinear A
  let g := gronwallBound ‖(x,p)‖ ‖L‖ b
  have cg : Continuous g := continuous_iff_continuousAt.mpr
    fun r => (hasDerivAt_gronwallBound _ _ _ r).continuousAt
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := 0) (b := h)).exists_bound_of_continuousOn cg.continuousOn
  refine ⟨C,fun s q v m hq hv t ht => ?_⟩
  let f := fun r => (q r,v r) - s • (w r,u r)
  let e := fun r => ((0:X),F (q r) - A (q r))
  have df (r : ℝ) : HasDerivAt f (L (f r) + e r) r := by
    convert ((m.position r).prodMk (m.velocity r)).sub
      (((mw.position r).prodMk (mw.velocity r)).const_smul s) using 1
    change L ((q r,v r) - s • (w r,u r)) + e r = _
    rw [map_sub,map_smul]
    ext <;> simp [L,liftLinear,e]
  have hg (r : ℝ) : ‖L (f r) + e r‖ ≤ ‖L‖ * ‖f r‖ + b := by
    have h' : ‖e r‖ ≤ b := by simpa [e,Prod.norm_def] using o.bound (q r)
    exact (norm_add_le _ _).trans (add_le_add (L.le_opNorm _) h')
  have h0 : ‖f 0‖ ≤ ‖(x,p)‖ := by simp [f,hq,hv,hw]
  have hi := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := h)
    (f' := fun r => L (f r) + e r) (HasDerivAt.continuousOn fun r _ => df r)
    (fun r _ => (df r).hasDerivWithinAt) h0 (fun r _ => hg r) t ht
  rw [sub_zero] at hi
  exact (norm_fst_le (f t)).trans (hi.trans ((le_abs_self (g t)).trans (hc _ ht)))

assert_kernel_only linear_response
assert_kernel_only Offset.tracks

end TetraStereo.Engine.RingSaddle.Passage
end
