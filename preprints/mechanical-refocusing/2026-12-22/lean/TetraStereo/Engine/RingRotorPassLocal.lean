import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassCap
import TetraStereo.Engine.RingRotorPassIdentify

/-!
# Time reversal brings the force measurement back to the initial shape
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


variable {B a : ℝ}

/-- A strict budget cap only at departure. -/
def capped (F : X → X) (L : Set ℝ) (B : ℝ) :=
  below (travel F L) B

theorem Work.limit (hf : Work F U) (L : Set ℝ) :
    Reversible (Passage.limit (travel F L)) U :=
  (hf.reverse L).limit hf.diff.continuous travel_nonneg

/-- The two bounds concern the endpoints only. -/
theorem Motion.tied (h : Motion F q v) (hf : Work F U) (hg : Work G V)
    (he : capped F L B = capped G M B)
    {s : ℝ} (hs : s ∈ L) (h₁ : kinetic (v 0) < B) (h₂ : kinetic (v s) < B) :
    (U - V) (q s) = (U - V) (q 0) := by
  refine below_change (hf.limit L) (hg.limit M) he ⟨_,_,s,h,hs,rfl,rfl,rfl⟩ h₁ ?_ h₂
  exact ⟨_,_,s,h.reverse s,hs,by simp,by simp,by simp [kinetic]⟩

/-- Zero derivative from a repeated value along any punctured sequence. -/
theorem flat {f : ℝ → ℝ} {c r : ℝ} (hd : HasDerivAt f c a)
    (h : ∃ᶠ t in 𝓝[≠] a, f t = r) : c = 0 := by
  have hr : f a = r := tendsto_nhds_unique_of_frequently_eq
    (hd.continuousAt.continuousWithinAt (s := {a}ᶜ)) tendsto_const_nhds h
  refine tendsto_nhds_unique_of_frequently_eq
    (hasDerivAt_iff_tendsto_slope.mp hd) tendsto_const_nhds ?_
  exact h.mono fun t ht => by simp [slope_def_field,ht,hr]

theorem Motion.slopes (h : Motion F q v) (hf : Work F U) (hg : Work G V)
    (he : capped F L B = capped G M B)
    (ha : ∃ᶠ t in 𝓝[≠] a, t ∈ L) (h₁ : kinetic (v 0) < B) (h₂ : kinetic (v a) < B) :
    ⟪F (q a), v a⟫_ℝ = ⟪G (q a), v a⟫_ℝ := by
  have hv : ContinuousAt (fun t => kinetic (v t)) a :=
    ((h.velocity a).continuousAt.norm.pow 2).div_const 2
  have hs : ∀ᶠ t in 𝓝[≠] a, kinetic (v t) < B :=
    (hv.eventually (gt_mem_nhds h₂)).filter_mono nhdsWithin_le_nhds
  have hd := ((hf (q a)).sub (hg (q a))).comp_hasDerivAt a (h.position a)
  have hz := flat hd ((ha.and_eventually hs).mono
    (fun _ hx => h.tied hf hg he hx.1 h₁ hx.2))
  simpa only [ContinuousLinearMap.sub_apply,innerSL_apply_apply,inner_neg_left,
    sub_eq_zero,neg_inj] using hz


/-- Reverse the reference trajectory from the nominal duration, even if
that exact duration is missing from the survey. No derivative of the
flow with respect to its launch is involved. -/
theorem Motion.initial (h : Motion F q v) (hf : Work F U) (hg : Work G V)
    (he : capped F L B = capped G M B)
    (ha : ∃ᶠ t in 𝓝[≠] a, t ∈ L) (h₁ : kinetic (v 0) < B) (h₂ : kinetic (v a) < B) :
    ⟪F (q 0), v 0⟫_ℝ = ⟪G (q 0), v 0⟫_ℝ := by
  have hp := (h.reverse a).slopes hf hg he ha
    (by simpa [kinetic] using h₂) (by simpa [kinetic] using h₁)
  simpa only [sub_self,inner_neg_right,neg_inj] using hp


assert_kernel_only Work.limit
assert_kernel_only Motion.tied
assert_kernel_only flat
assert_kernel_only Motion.slopes
assert_kernel_only Motion.initial

end TetraStereo.Engine.RingSaddle.Passage
end
