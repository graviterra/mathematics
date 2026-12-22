import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefJetVertical

/-!
# Removing an already silent force coefficient costs no further derivatives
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

/-- An order-seven match leaves two powers to test the order-five
coefficient, including after removing lower-order invisible terms. -/
theorem Refocus.Split.peel (r : Split F U A T)
    (af : AnalyticOnNhd ℝ F univ) (hg : Complete G) (ag : AnalyticOnNhd ℝ G univ)
    (hg₀ : G 0 = 0) (hl : h ∈ L) (hn : h ≠ 0)
    {t : ℝ} (ht : t ∈ L) (hj : SameJet (r.complete.atTime |t|) (hg.atTime |t|))
    {D : ℝ → X} {m : ℕ} (hm : m ≤ 5)
    (he : ∀ s : ℝ, F (s • x)-G (s • x)-(s^m) • D s ∈ quiet A T L)
    (p : X) :
    Tendsto (fun s : ℝ => (s^2)⁻¹ • verticalBlock r.complete |t| (s • x,s • p) (D s))
      (𝓝[≠] 0) (𝓝 0) := by
  have hs : Tendsto (fun s : ℝ => s^(5-m)) (𝓝[≠] 0) (𝓝 ((0:ℝ)^(5-m))) :=
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).pow _
  have hq := hs.smul (hj.vertical af ag hg₀ x p)
  rw [smul_zero] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hne
  change s ≠ 0 at hne
  have hv := r.quiet_vertical hl hn (he s) ht (s • x,s • p)
  rw [map_sub,map_smul,sub_eq_zero] at hv
  rw [hv,smul_smul,smul_smul]
  congr 1
  rw [mul_comm _ (s^m),← mul_assoc,← pow_add,show m+(5-m) = 5 by omega]
  field_simp

assert_kernel_only Refocus.Split.peel

end TetraStereo.Engine.RingSaddle.Passage
end
