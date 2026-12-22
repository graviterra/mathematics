import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusLinks

/-!
# Exact derivative bounds from generic single-time observations

Sources and destinations may be confined to different open sets.
The cost comparisons need only use pairs with a common observed
source. No continuity is required of the derivative being tested.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter Endpoint
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {U V : X → ℝ} {F : X → X} {L : Set ℝ}
  {h B C : ℝ} {z : X × X} {A D : Set X}

def Comparisons (S : Spectrum X) (A D : Set X) (B C : ℝ) (V : X → ℝ) :=
  ∀ a ∈ A, ∀ x ∈ D, ∀ y ∈ D, link S B a x → link S B a y →
    ‖V y - V x‖ ≤ C * ‖y-x‖

variable [FiniteDimensional ℝ X]

theorem directional (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Differentiable ℝ V) (hl : h ∈ closure L)
    (he : Comparisons (limit (travel F L)) A D B C V) (ho : IsOpen D)
    (ha : z.1 ∈ A) (hy : (hc.atTime h z).1 ∈ D)
    (h₁ : kinetic z.2 < B) (h₂ : kinetic (hc.atTime h z).2 < B)
    (u : X) :
    ‖fderiv ℝ V (hc.atTime h z).1 (jacobian hc z h (0,u)).1‖ ≤
      C * ‖(jacobian hc z h (0,u)).1‖ := by
  let p := fun s : ℝ => (z.1,z.2+s • u)
  let q := fun s : ℝ => (hc.atTime h (p s)).1
  have hp : HasDerivAt p (0,u) 0 := by
    simpa [p] using (hasDerivAt_const (0:ℝ) z.1).prodMk
      ((hasDerivAt_const (0:ℝ) z.2).add ((hasDerivAt_id' (0:ℝ)).smul_const u))
  have h₀ : p 0 = z := by simp [p]
  have hq : HasDerivAt q (jacobian hc z h (0,u)).1 0 := by
    have hh := ((linearization hc hd (p 0)).2 h).hasFDerivAt.fst.comp_hasDerivAt 0 hp
    rw [h₀] at hh
    exact hh
  have hf := (hv (q 0)).hasFDerivAt.comp_hasDerivAt 0 hq
  have hq₀ : q 0 = (hc.atTime h z).1 := by simp [q,h₀]
  rw [hq₀] at hf
  have hp' : Tendsto p (𝓝 0) (𝓝 z) := h₀ ▸ hp.continuousAt.tendsto
  have hs : ∀ᶠ t in 𝓝 (0:ℝ),
      q t ∈ D ∧ link (limit (travel F L)) B z.1 (q t) := by
    have hq' := hq.continuousAt.eventually (ho.mem_nhds (show q 0 ∈ D by rw [hq₀]; exact hy))
    filter_upwards [hq',hp'.eventually (slow_near hc hd h₁ h₂)] with t ht ht'
    exact ⟨ht,link_closure hc hd hu hl ht'.1 ht'.2⟩
  refine frequent_slope hf hq ((hs.filter_mono nhdsWithin_le_nhds).frequently) ?_
  intro s t hs' ht'
  exact he _ ha _ hs'.1 _ ht'.1 hs'.2 ht'.2

theorem regular_bound (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Differentiable ℝ V)
    (hh : h ∉ conjugate (jacobian hc z)) (hl : h ∈ closure L)
    (he : Comparisons (limit (travel F L)) A D B C V) (ho : IsOpen D) (hp : 0 ≤ C)
    (ha : (hc.atTime h z).1 ∈ A) (hx : z.1 ∈ D)
    (h₁ : kinetic z.2 < B) (h₂ : kinetic (hc.atTime h z).2 < B) :
    ‖fderiv ℝ V z.1‖ ≤ C := by
  let w := rev (hc.atTime h z)
  have hw : hc.atTime h w = rev z := reversible hc hd h z
  have h₃ : kinetic w.2 < B := by simpa [w,rev,kinetic] using h₂
  have h₄ : kinetic (hc.atTime h w).2 < B := by rw [hw]; simpa [rev,kinetic] using h₁
  apply ContinuousLinearMap.opNorm_le_bound _ hp
  intro v
  obtain ⟨u,hu'⟩ := reverse_surjective hc hd hh v
  have hh' := directional hc hd hu hv hl he ho (z := w) ha (by rw [hw]; exact hx) h₃ h₄ u
  change (jacobian hc w h (0,u)).1 = v at hu'
  rw [hu',hw] at hh'
  exact hh'

theorem generic_bound (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Differentiable ℝ V)
    (hh : h ∉ exceptions hc) (hl : h ∈ closure L)
    (he : Comparisons (limit (travel F L)) A D B C V)
    (ha : IsOpen A) (ho : IsOpen D) (hp : 0 ≤ C)
    (hy : (hc.atTime h z).1 ∈ A) (hx : z.1 ∈ D)
    (h₁ : kinetic z.2 < B) (h₂ : kinetic (hc.atTime h z).2 < B) :
    ‖fderiv ℝ V z.1‖ ≤ C := by
  apply bound_position hc hv hh hp
  filter_upwards [((hc.at_continuous hd h).fst.continuousAt.eventually (ha.mem_nhds hy)),
    continuous_fst.continuousAt.eventually (ho.mem_nhds hx),slow_near hc hd h₁ h₂]
    with w hw hw' hw''
  intro hr
  exact regular_bound hc hd hu hv hr hl he ho hp hw hw' hw''.1 hw''.2

assert_kernel_only directional
assert_kernel_only regular_bound
assert_kernel_only generic_bound

end TetraStereo.Engine.RingSaddle.Passage.Census
end
