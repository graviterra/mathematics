import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeReturn
import TetraStereo.Engine.RingRotorPassStability

/-!
# Testing slopes only on nearby low-energy returns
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


variable {D : Set X} {z : X} {B a C : ℝ}

/-- A visible edge. Both infima are strictly under the cap. -/
def link (S : Spectrum X) (B : ℝ) (x y : X) :=
  Edge S x y ∧ Edge S y x ∧ cost S x y < B ∧ cost S y x < B

/-- Only pairs of destinations sharing an observed source are compared.
All three positions must lie in D. The source may depend on the pair. -/
def OnReturns (S : Spectrum X) (D : Set X) (B C : ℝ) (W : X → ℝ) :=
  ∀ z ∈ D, ∀ x ∈ D, ∀ y ∈ D, link S B z x → link S B z y →
    ‖W y - W x‖ ≤ C * ‖y-x‖

omit [InnerProductSpace ℝ X] in
theorem slow_edge (hs : Reversible (limit S) U) {k : ℝ} (hk : k ∈ S x y)
    (hb : k < B) : Edge (limit S) x y ∧ cost (limit S) x y < B := by
  obtain ⟨r,hr,hB⟩ := exists_between hb
  have hv : r ∈ limit S x y := subset_closure (s := possible S) ⟨k,hk,hr⟩
  exact ⟨⟨r,hv⟩,(csInf_le (hs.lower x y) hv).trans_lt hB⟩

theorem Motion.slow (h : Motion F q v) (hu : Work F U)
    {t : ℝ} (ht : t ∈ L) (h₀ : kinetic (v 0) < B) (h₁ : kinetic (v t) < B) :
    link (limit (travel F L)) B (q 0) (q t) := by
  obtain ⟨e,d⟩ := slow_edge (x := q 0) (y := q t) (hu.limit L)
    ⟨q,v,t,h,ht,rfl,rfl,rfl⟩ h₀
  obtain ⟨e',d'⟩ := slow_edge (x := q t) (y := q 0) (hu.limit L)
    ⟨_,_,t,h.reverse t,ht,by simp,by simp,by simp [kinetic]⟩ h₁
  exact ⟨e,e',d,d'⟩

theorem frequent_slope {P : ℝ → Prop} {f : ℝ → ℝ} {r : ℝ}
    (hf : HasDerivAt f r a) (hq : HasDerivAt q x a)
    (h : ∃ᶠ t in 𝓝[≠] a, P t)
    (he : ∀ s t, P s → P t → ‖f t - f s‖ ≤ C * ‖q t - q s‖) :
    ‖r‖ ≤ C * ‖x‖ := by
  have h₀ (t : ℝ) (ht : P t) : ‖f t - f a‖ ≤ C * ‖q t - q a‖ := by
    refine le_of_tendsto_of_tendsto_of_frequently (b := 𝓝[≠] a)
      ((tendsto_const_nhds.sub (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).norm)
      (((tendsto_const_nhds.sub (hq.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).norm).const_mul C) ?_
    exact h.mono fun s hs => he s t hs ht
  refine le_of_tendsto_of_tendsto_of_frequently
    (hasDerivAt_iff_tendsto_slope.mp hf).norm
    ((hasDerivAt_iff_tendsto_slope.mp hq).norm.const_mul C) ?_
  apply h.mono
  intro t ht
  rw [slope_def_module,slope_def_module,norm_smul,norm_smul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h₀ t ht) (norm_nonneg _)

theorem OnReturns.velocity (hr : OnReturns (limit (travel F L)) D B C V)
    (hu : Work F U) (hv : Work G V) (ho : IsOpen D) (h : Motion F q v)
    (ha : ∃ᶠ t in 𝓝[≠] a, t ∈ L) (hx : q 0 ∈ D) (hy : q a ∈ D)
    (h₀ : kinetic (v 0) < B) (h₁ : kinetic (v a) < B) :
    ‖⟪G (q a), v a⟫_ℝ‖ ≤ C * ‖v a‖ := by
  have ht : ∀ᶠ t in 𝓝 a, kinetic (v t) < B :=
    (((h.velocity a).continuousAt.norm.pow 2).div_const 2).eventually (gt_mem_nhds h₁)
  have hs : ∀ᶠ t in 𝓝 a, q t ∈ D := (h.position a).continuousAt.eventually (ho.mem_nhds hy)
  have hp := ha.and_eventually ((hs.and ht).filter_mono nhdsWithin_le_nhds)
  have hd := (hv (q a)).comp_hasDerivAt a (h.position a)
  have he := frequent_slope hd (h.position a) hp (C := C) fun s t h' k' =>
    hr _ hx _ h'.2.1 _ k'.2.1 (h.slow hu h'.1 h₀ h'.2.2) (h.slow hu k'.1 h₀ k'.2.2)
  simpa only [innerSL_apply_apply,inner_neg_left,norm_neg] using he


assert_kernel_only slow_edge
assert_kernel_only Motion.slow
assert_kernel_only frequent_slope
assert_kernel_only OnReturns.velocity

end TetraStereo.Engine.RingSaddle.Passage
end
