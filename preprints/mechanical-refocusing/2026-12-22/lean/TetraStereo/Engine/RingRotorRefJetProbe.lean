import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCutoff

/-!
# A vanishing odd response through cubic order forces a dark resonant mode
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

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : ι → X →L[ℝ] Y}
    {e f' : ι → Bond X Y} {I I' : Finset ι} {i : ι}
    {P : X →L[ℝ] X}

variable {j : ℕ} {s : ℝ} {S : X →L[ℝ] X}
    {N : ℝ → X → X} {W : Submodule ℝ X}

theorem Cubic.block_silent (c : Cubic F P A T N)
    (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ) (hu : Work F U)
    (hh : 0 ≤ h) (mw : Motion P w u) (hw : w 0 = 0)
    (hb : verticalBlock hc h (0,0) (u 0) = 0)
    (ho : Tendsto (fun s : ℝ => (s^3)⁻¹ •
        ((hc.atTime h (0,s • u 0)).1 - (hc.atTime h (0,(-s) • u 0)).1))
        (𝓝[≠] 0) (𝓝 0)) :
    w h = 0 ∧ ∀ t ∈ Icc 0 h, T (w t) = 0 := by
  have he : w h = 0 := by
    rw [← divided_linear hc ha c.still mw hw (c.derivative ha.contDiff),divided_zero,hb]
  refine ⟨he,fun y hy => ?_⟩
  by_contra hn
  have hp : 0 < h := by
    apply lt_of_le_of_ne hh
    intro eq
    have hz : y = 0 := le_antisymm (hy.2.trans_eq eq.symm) hy.1
    exact hn (by rw [hz,hw,map_zero])
  obtain ⟨g,hg,hg0,_,hg'⟩ := c.leading hc ha hu hp mw hw he ⟨y,hy,hn⟩
  have ht : Tendsto (fun s : ℝ => g s + g (-s)) (𝓝[≠] 0) (𝓝 (g 0+g 0)) := by
    have hcont : Continuous (fun s : ℝ => g s + g (-s)) := by fun_prop
    simpa only [neg_zero] using (hcont.continuousAt (x := 0)).continuousWithinAt
      (s := {0}ᶜ) |>.tendsto
  have hz : Tendsto (fun s : ℝ => g s + g (-s)) (𝓝[≠] 0) (𝓝 0) := by
    have hi := ((innerSL ℝ (u h)).continuous.continuousAt.tendsto.comp ho)
    rw [map_zero] at hi
    refine hi.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change s ≠ 0 at hs
    simp only [Function.comp_apply,innerSL_apply_apply,real_inner_smul_right,
      inner_sub_right,hg']
    field_simp
    ring
  linarith [tendsto_nhds_unique ht hz]

assert_kernel_only Cubic.block_silent

end TetraStereo.Engine.RingSaddle.Passage
end
