import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFiniteSample
import TetraStereo.Engine.RingRotorRefPlanes

/-!
# Within-lag variations of actual launches span the visible space

Only the original lags and strict budget are used, even when the closed
observation contains more points. The source need not be at equilibrium.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.FiniteCloud

open Set Filter Endpoint Refocus
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F : X → X} {U : X → ℝ} {A T : X →L[ℝ] X} {L : Set ℝ} {h B : ℝ} {x d : X}

abbrev Shot (X : Type) [NormedAddCommGroup X] (L : Set ℝ) (B : ℝ) :=
  L × {p : X // kinetic p < B}

def family (hc : Complete F) (L : Set ℝ) (x : X) (B : ℝ) (i : Shot X L B) (p : X) :=
  (hc.atTime i.1 (x,p)).1

def dest (hc : Complete F) (L : Set ℝ) (x : X) (B : ℝ) (i : Shot X L B) :=
  family hc L x B i i.2

omit [FiniteDimensional ℝ X] in
theorem in_cloud (hc : Complete F) :
    range (dest hc L x B) ⊆ cloud F L x B := by
  rintro _ ⟨i,rfl⟩
  exact cloud.contains hc (subset_closure i.1.property) i.2.property

omit [FiniteDimensional ℝ X] in
theorem time_cont (hc : Complete F) (x p d : X) :
    Continuous (fun t => ⟪d,(hc.atTime t (x,p)).1⟫_ℝ) := by
  have ht : Continuous (fun t => hc.atTime t (x,p)) :=
    continuous_iff_continuousAt.mpr fun t => (hc.solves (x,p) t).continuousAt
  exact continuous_const.inner ht.fst

/-- Orthogonality to all actual within-lag variations suffices, because
the resulting equality extends continuously to the closure of the lags. -/
theorem of_variations (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ) (hb : 0 < B)
    (hv : ∀ i, ⟪d,variation (dest r.complete L x B) (family r.complete L x B) i⟫_ℝ = 0) :
    d ∈ quiet A T (closure L) := by
  obtain ⟨_,_,_,o,g⟩ := r.tail
  apply cloud_quiet g o r.complete ha (x := x)
  intro t ht
  refine ⟨0,⟪d,(r.complete.atTime t (x,0)).1⟫_ℝ,(slow_zero hb).mono fun p hp => ?_⟩
  apply closure_minimal _ (isClosed_eq (time_cont r.complete x p d)
    (time_cont r.complete x 0 d)) ht
  intro s hs
  have he := hv (⟨s,hs⟩,⟨p,hp⟩)
  rw [variation,inner_sub_right,sub_eq_zero] at he
  exact he

theorem variation_visible (r : Split F U A T) (hl : h ∈ closure L) (hn : h ≠ 0)
    (i : Shot X L B) :
    variation (dest r.complete L x B) (family r.complete L x B) i ∈
      (quiet A T (closure L))ᗮ := by
  apply quiet_perp r.symm hl hn
  intro d k hd
  have axis := (r.axis _ _ hd).reads (hd.times i.1 (subset_closure i.1.property))
  have a := axis _ _ (r.complete.run (x,i.2))
  have b := axis _ _ (r.complete.run (x,0))
  rw [r.complete.start] at a b
  exact a.trans b.symm

theorem variation_span (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ closure L) (hn : h ≠ 0) (x : X) (hb : 0 < B) :
    Submodule.span ℝ (range (variation (dest r.complete L x B) (family r.complete L x B))) =
      (quiet A T (closure L))ᗮ := by
  let V := Submodule.span ℝ (range
    (variation (dest r.complete L x B) (family r.complete L x B)))
  have he : Vᗮ = quiet A T (closure L) := by
    ext d
    constructor
    · intro hd
      apply of_variations r ha hb (x := x)
      intro i
      rw [real_inner_comm]
      exact hd _ (Submodule.subset_span (mem_range_self i))
    · intro hd
      have inc : V ≤ (quiet A T (closure L))ᗮ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact variation_visible r hl hn i
      intro u hu
      rw [real_inner_comm]
      exact inc hu d hd
  rw [← he,Submodule.orthogonal_orthogonal]

assert_kernel_only in_cloud
assert_kernel_only time_cont
assert_kernel_only of_variations
assert_kernel_only variation_visible
assert_kernel_only variation_span

end TetraStereo.Engine.RingSaddle.Passage.FiniteCloud
end
