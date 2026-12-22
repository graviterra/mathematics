import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderPointBound
import Mathlib.Algebra.Module.Submodule.Union

/-!
# One direction for finitely many force measurements

Choose a line in the reversing subspace avoiding all proper kernels
from both the positions and the measurements. A common translation in
the fixed subspace handles every remaining measurement.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h t k : ℝ} {x y d : X}

open Filter
variable {ι Y : Type} [Finite ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {J : ι → X →ₗ[ℝ] Y} {p : ι → X} {e : X}

/-- Test containment in a finite family of subspaces with a single vector. -/
theorem simultaneous_vector (W : Submodule ℝ X) (S : ι → Submodule ℝ X) :
    ∃ z ∈ W, ∀ i, z ∈ S i → W ≤ S i := by
  let I := {i : ι // ¬W ≤ S i}
  let R := fun i : I => (S i.val).comap W.subtype
  have proper (i : I) : R i ≠ ⊤ := by
    intro eq
    apply i.property
    intro x hx
    have he : (⟨x,hx⟩ : W) ∈ R i := by rw [eq]; trivial
    exact he
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top R proper
  refine ⟨z,z.property,fun i hi => ?_⟩
  by_contra h
  exact hz ⟨i,h⟩ hi

theorem simultaneous_offset (W : Submodule ℝ X)
    (ha : ∀ i, J i (p i) = 0 → ¬W ≤ LinearMap.ker (J i)) :
    ∃ b ∈ W, ∀ i, J i (p i + b) ≠ 0 := by
  obtain ⟨z,hz,h⟩ := simultaneous_vector W (fun i => LinearMap.ker (J i))
  have all : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, J i (p i) + t • J i z ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases hp : J i (p i) = 0
    · have ne : J i z ≠ 0 := fun eq => ha i hp (h i eq)
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hp,zero_add]
      exact smul_ne_zero (show 0 < t from ht).ne' ne
    · have hc : Continuous (fun t : ℝ => J i (p i) + t • J i z) := by fun_prop
      exact (hc.continuousAt.eventually (isOpen_ne.mem_nhds
        (show J i (p i) + (0:ℝ) • J i z ≠ 0 by simpa using hp))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht⟩ := all.exists
  exact ⟨t • z,W.smul_mem _ hz,fun i => by rw [map_add,map_smul]; exact ht i⟩

variable [FiniteDimensional ℝ X]

theorem Split.simultaneous_slope (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (ha : ∀ i, ∃ d ∈ missedAt F L (p i), J i d ≠ 0) :
    ∃ e ∈ flipSpace A T L, ∀ μ : ℝ, μ ≠ 0 → ∃ b ∈ fixedSpace A T L,
      ∀ i, J i ((μ*⟪e,p i⟫_ℝ) • e + b) ≠ 0 := by
  let S : ι ⊕ ι → Submodule ℝ X := Sum.elim
    (fun i => LinearMap.ker (J i)) (fun i => LinearMap.ker (innerSL ℝ (p i)).toLinearMap)
  obtain ⟨e,he,gen⟩ := simultaneous_vector (flipSpace A T L) S
  refine ⟨e,he,fun μ hμ => simultaneous_offset (fixedSpace A T L) ?_⟩
  intro i hi hfix
  obtain ⟨z,hz,ne⟩ := ha i
  apply ne
  rw [map_smul] at hi
  rcases smul_eq_zero.mp hi with hz'|hj
  · have hx : p i ∈ (flipSpace A T L)ᗮ := by
      have hi' : ⟪p i,e⟫_ℝ = 0 := (real_inner_comm _ _).trans ((mul_eq_zero.mp hz').resolve_left hμ)
      intro d hd
      rw [real_inner_comm]
      exact gen (.inr i) hi' hd
    exact hfix (r.missedAt_fixed_le hl hn hx hz)
  · have hf : flipSpace A T L ≤ LinearMap.ker (J i) := gen (.inl i) hj
    have hw : resonantSpace A T L ≤ LinearMap.ker (J i) := by
      refine Submodule.span_le.mpr ?_
      rintro d ⟨k,u⟩
      by_cases s : changesSign L k
      · exact hf (Submodule.subset_span ⟨k,u,s⟩)
      · exact hfix ⟨Submodule.subset_span ⟨k,u⟩,u.perp_flipSpace r.symm s⟩
    exact hw (r.missedAt_le hl hn _ hz)

assert_kernel_only simultaneous_vector
assert_kernel_only simultaneous_offset
assert_kernel_only Split.simultaneous_slope

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
