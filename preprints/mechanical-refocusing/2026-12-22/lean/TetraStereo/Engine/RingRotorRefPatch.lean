import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefInterval

/-!
# The displacement span at one equilibrium is the full visible subspace
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}


/-- Linear span of observed displacements in a chosen destination patch. -/
def patchSpan (F : X → X) (L : Set ℝ) (x : X) (B : ℝ) (D : Set X) :=
  Submodule.span ℝ ((fun y => y-x) '' (D ∩ cloud F L x B))

theorem quiet_at_rest (r : Split F U A T) (hl : h ∈ closure L) (hn : h ≠ 0)
    (hx : F x = 0) (he : Edge (limit (travel F L)) x y) :
    y-x ∈ (quiet A T (closure L))ᗮ := by
  have inc : quiet A T (closure L) ≤ LinearMap.ker (innerSL ℝ (y-x)).toLinearMap := by
    rw [quiet_eq_span r.symm hl hn]
    refine Submodule.span_le.mpr ?_
    rintro d ⟨k,hd⟩
    have ax := r.axis d k hd
    have hz := Axis.zero_at_rest ax hx
    have hs := Axis.signs ax (fun t ht => hd.times t (subset_closure ht)) he
    change ⟪y-x,d⟫_ℝ = 0
    rw [real_inner_comm,inner_sub_right,hz,sub_zero]
    simpa [hz] using hs
  intro d hd
  rw [real_inner_comm]
  exact inc hd

theorem rest_windows (hc : Complete F) (hf : ContDiff ℝ 1 F) (hx : F x = 0)
    (hb : 0 < B) (hD : D ∈ 𝓝 x) (L : Set ℝ) :
    hasWindows hc L x (D ∩ cloud F L x B) := by
  intro t ht
  have hc' : Continuous (fun a : X => (hc.atTime t (x,a)).1) :=
    ((hc.at_continuous hf t).comp (continuous_const.prodMk continuous_id)).fst
  have hv : ∀ᶠ a in 𝓝 (0:X), (hc.atTime t (x,a)).1 ∈ D :=
    hc'.continuousAt.eventually (show D ∈ 𝓝 (hc.atTime t (x,0)).1 by rwa [still hc hf hx])
  exact ⟨0,(hv.and (slow_zero hb)).mono fun _ e => ⟨e.1,cloud.contains hc ht e.2⟩⟩

/-- All force values that can differ somewhere under an identical global
survey, computed from a germ of the cloud at one equilibrium. -/
theorem germ_range (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ closure L) (hn : h ≠ 0) (hx : F x = 0)
    (hb : 0 < B) (hD : D ∈ 𝓝 x) :
    missed F L = ((patchSpan F L x B D)ᗮ : Set X) := by
  ext d
  constructor
  · intro hd
    rw [r.missed_eq] at hd
    have inc : patchSpan F L x B D ≤ (quiet A T (closure L))ᗮ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨y,⟨_,hy⟩,rfl⟩
      exact quiet_at_rest r hl hn hx (cloud.edge hy)
    intro u hu
    rw [real_inner_comm]
    exact inc hu d hd
  · intro hd
    apply finite_missed r ha (rest_windows r.complete r.regular hx hb hD L)
    apply (finite_singleton ⟪d,x⟫_ℝ).subset
    rintro _ ⟨y,hy,rfl⟩
    have hz : ⟪y-x,d⟫_ℝ = 0 :=
      hd _ (Submodule.subset_span (mem_image_of_mem _ hy))
    rw [real_inner_comm,inner_sub_right] at hz
    exact sub_eq_zero.mp hz

theorem germ_span (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ closure L) (hn : h ≠ 0) (hx : F x = 0)
    (hb : 0 < B) (hD : D ∈ 𝓝 x) :
    patchSpan F L x B D = (quiet A T (closure L))ᗮ := by
  have he : quiet A T (closure L) = (patchSpan F L x B D)ᗮ := by
    ext d
    exact Set.ext_iff.mp ((r.missed_eq L).symm.trans (germ_range r ha hl hn hx hb hD)) d
  rw [he,Submodule.orthogonal_orthogonal]

assert_kernel_only quiet_at_rest
assert_kernel_only rest_windows
assert_kernel_only germ_range
assert_kernel_only germ_span

end TetraStereo.Engine.RingSaddle.Passage
end
