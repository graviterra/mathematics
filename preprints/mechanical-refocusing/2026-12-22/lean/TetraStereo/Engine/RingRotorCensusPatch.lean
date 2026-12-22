import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusLine
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Module.Convex

/-!
# From lines to open sets

A countable collection of segments detects violations of a local
derivative bound. The exceptional time set is shared by every open
patch, all thresholds and every differentiable scalar function.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter Metric
open scoped Topology

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def patchTimes (P : Y → ℝ → Prop) :=
  {t : ℝ | ∃ (f : Y → ℝ) (C : ℝ), Differentiable ℝ f ∧ 0 ≤ C ∧
    ∃ z, C < ‖fderiv ℝ f z‖ ∧ ∀ᶠ w in 𝓝 z, C < ‖fderiv ℝ f w‖ → P w t}

theorem detects {D : Set Y} (hd : Dense D) {f : Y → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} (hp : 0 ≤ C) {z : Y} (hz : C < ‖fderiv ℝ f z‖) {ε : ℝ} (he : 0 < ε) :
    ∃ a ∈ D, ∃ b ∈ D, a ∈ ball z ε ∧ b ∈ ball z ε ∧ C*‖b-a‖ < ‖f b-f a‖ := by
  by_contra! hu
  refine hz.not_ge (norm_fderiv_le_of_lip' ℝ hp ?_)
  have hc (a : Y) (ha : a ∈ ball z ε) (hd' : a ∈ D) :
      ∀ b ∈ ball z ε, ‖f b-f a‖ ≤ C*‖b-a‖ := by
    have hi : ball z ε ∩ D ⊆ {b | ‖f b-f a‖ ≤ C*‖b-a‖} := fun b h => hu a hd' b h.2 ha h.1
    exact (hd.open_subset_closure_inter isOpen_ball).trans (closure_minimal hi
      (isClosed_le (hf.continuous.sub continuous_const).norm
        (continuous_const.mul (continuous_id.sub continuous_const).norm)))
  filter_upwards [ball_mem_nhds z he] with b hb
  have hi : ball z ε ∩ D ⊆ {a | ‖f b-f a‖ ≤ C*‖b-a‖} := fun a h => hc a h.1 h.2 b hb
  exact closure_minimal hi (isClosed_le (continuous_const.sub hf.continuous).norm
    (continuous_const.mul (continuous_const.sub continuous_id).norm))
    (hd.open_subset_closure_inter isOpen_ball (mem_ball_self he))

theorem countable_patch [TopologicalSpace.SeparableSpace Y] {P : Y → ℝ → Prop}
    (hp : ∀ z t, ∀ᶠ r in 𝓝[≠] t, ¬ P z r) : (patchTimes P).Countable := by
  obtain ⟨D,hd,hs⟩ := TopologicalSpace.exists_countable_dense Y
  have hl (a b : Y) := countable_line (P := fun s t => P (AffineMap.lineMap a b s) t)
    (fun _ _ => hp _)
  refine (hd.biUnion fun a _ => hd.biUnion fun b _ => hl a b).mono ?_
  rintro t ⟨f,C,hf,hp',z,hz,ht⟩
  obtain ⟨ε,he,he'⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨a,ha,b,hb,ha',hb',hne⟩ := detects hs hf hp' hz he
  let l : ℝ →ᵃ[ℝ] Y := AffineMap.lineMap a b
  refine mem_iUnion₂.mpr ⟨a,ha,mem_iUnion₂.mpr ⟨b,hb,f ∘ l,C*‖b-a‖,
    hf.comp l.differentiable,by simpa [l] using hne,?_⟩⟩
  intro s hss hg
  apply he' ((convex_ball z ε).lineMap_mem ha' hb' (Ioc_subset_Icc_self hss))
  by_contra! hzero
  have hu : HasDerivAt l (b-a) s := AffineMap.hasDerivAt_lineMap
  rw [((hf (l s)).hasFDerivAt.comp_hasDerivAt s hu).deriv] at hg
  exact hg.not_ge (((fderiv ℝ f (l s)).le_opNorm (b-a)).trans
    (mul_le_mul_of_nonneg_right hzero (norm_nonneg _)))

theorem bound_patch {P : Y → ℝ → Prop} {t : ℝ} (ht : t ∉ patchTimes P)
    {f : Y → ℝ} (hf : Differentiable ℝ f) {C : ℝ} (hp : 0 ≤ C) {z : Y}
    (he : ∀ᶠ w in 𝓝 z, ¬ P w t → ‖fderiv ℝ f w‖ ≤ C) : ‖fderiv ℝ f z‖ ≤ C := by
  by_contra! hh
  exact ht ⟨f,C,hf,hp,z,hh,he.mono fun _ h h' => by_contra fun hn => h'.not_ge (h hn)⟩

assert_kernel_only detects
assert_kernel_only countable_patch
assert_kernel_only bound_patch

end TetraStereo.Engine.RingSaddle.Passage.Census
end
