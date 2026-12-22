import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeShell
import TetraStereo.Engine.RingRotorPassVisible

/-!
# Which observation windows can supply the slow return?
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

/-- The observable travel times have accumulation points at every
positive-index difference of some infinite sequence. The sequence
itself need not be observed. -/
def Returns (L : Set ℝ) : Prop :=
  ∃ s : ℕ → ℝ, ∀ i j, i < j → ∃ᶠ t in 𝓝[≠] (s j - s i), t ∈ L

theorem repeated {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    (p : ℕ → Y → Y) (hp : ∀ n, MeasurePreserving (p n) μ μ)
    {A : Set Y} (ha : MeasurableSet A) (he : μ A ≠ 0) :
    ∃ i j, i < j ∧ ∃ z, p i z ∈ A ∧ p j z ∈ A := by
  by_contra! hn
  let E := fun n => p n ⁻¹' A
  have hm (n) : MeasurableSet (E n) := (hp n).measurable ha
  have h (n) : μ (E n) = μ A := (hp n).measure_preimage ha.nullMeasurableSet
  have hd : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hi hj
    rcases hij.lt_or_gt with h | h
    · exact hn i j h z hi hj
    · exact hn j i h z hj hi
  have h' := measure_ne_top μ (⋃ n, E n)
  rw [measure_iUnion hd hm] at h'
  simp only [h] at h'
  exact h' (ENNReal.tsum_const_eq_top_of_ne_zero he)


variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- Every nonempty open phase patch contains a point which returns
to the patch at some accumulation time of the observations. -/
theorem Returns.visits (hl : Returns L) (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hu : Work F U) (hb : Confined U) {D : Set (X × X)} (ho : IsOpen D)
    (hn : D.Nonempty) :
    ∃ a : ℝ, (∃ᶠ t in 𝓝[≠] a, t ∈ L) ∧ ∃ z ∈ D, hc.atTime a z ∈ D := by
  obtain ⟨x,hx⟩ := hn
  let B := kinetic x.2 + U x.1 + 1
  haveI := hb.finite B
  have he : (volume.restrict (shell U B)) D ≠ 0 := by
    rw [Measure.restrict_apply ho.measurableSet]
    exact (ho.inter (hu.open_shell B)).measure_ne_zero volume ⟨x,hx,lt_add_one (kinetic x.2 + U x.1)⟩
  obtain ⟨s,hs⟩ := hl
  obtain ⟨i,j,hij,z,hi,hj⟩ := repeated (fun i => hc.atTime (s i))
    (fun i => hc.preserves hf hu B _) ho.measurableSet he
  refine ⟨_,hs i j hij,hc.atTime (s i) z,hi,?_⟩
  rw [← hc.at_add hf,add_sub_cancel]
  exact hj


assert_kernel_only repeated
assert_kernel_only Returns.visits

end TetraStereo.Engine.RingSaddle.Passage
end
