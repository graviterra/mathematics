import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphLoad

/-! # Bipartite graph criterion for arbitrary common schedules

The competitor may carry constant loads, may have arbitrary edge regularity,
and need only have a global potential. A centered competitor suffices whenever
one exists. Positive and negative return blocks can both change eigenbasis.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
variable {p : ι → Stretch} {Ω : Type}

namespace Graph

def Rival (J : ι → X →L[ℝ] Y) (p : ι → Stretch) (L : Set ℝ) : Prop :=
  ∃ (g : ι → Y → Y) (Z : X → ℝ), Work (assembled J g) Z ∧
    observation (Stretch.force J p) L = observation (assembled J g) L ∧
    ∃ i y, (p i).pull y - g i y ≠ (p i).pull 0 - g i 0

def Feasible (J : ι → X →L[ℝ] Y) (p : ι → Stretch) (L : Set ℝ)
    (S : Bool → Set ℝ) : Prop :=
  ∃ C : ι → Y →L[ℝ] Y, (∀ i, (C i).toLinearMap.IsSymmetric) ∧
    (∃ i y, C i y ≠ 0) ∧
    (∀ x, load J C x ∈ quiet (Stretch.stiffness J p) (Stretch.test J p) L) ∧
    Allowed (Stretch.stiffness J p) (Stretch.test J p) L (Stretch.stiffness J p + -load J C) S

theorem criterion (B : Bipartite Ω J) (ha : ∃ a, 0 < (p a).rest)
    (hl : h ∈ L) (hn : h ≠ 0) : Rival J p L ↔ Feasible J p L (spectrum L) := by
  have r := Stretch.split J p
  constructor
  · rintro ⟨g,Z,hg,ho,i,y,ne⟩
    obtain ⟨C,hc,he,hq⟩ := B.affine p ha (subset_closure hl) hn hg ho
    refine ⟨C,hc,⟨i,y,fun eq => ne ?_⟩,?_,?_⟩
    · rw [he,eq,zero_add]
    · intro x
      rw [load_apply]
      exact TimeTest.shrink subset_closure (hq x)
    have s := add_split r (negative (J := J) hc)
    apply required r s hl hn
    exact centered r s hl hn zero (by rw [zero,map_zero,add_zero]) _ (affine he) hg ho
  · rintro ⟨C,hc,⟨i,y,ne⟩,hq,spec⟩
    have s := add_split r (negative (J := J) hc)
    refine ⟨fun i y => (p i).pull y + -(C i y),Stretch.energy J p + quadratic (-load J C),?_,?_,i,y,?_⟩
    · rw [realize]
      exact s.work
    · rw [realize]
      apply sufficient r s hl hn spec
      intro x
      simpa using hq x
    · simpa using ne

theorem nontrivial (B : Incidence Ω J) {S : Bool → Set ℝ} (hf : Feasible J p L S) :
    quiet (Stretch.stiffness J p) (Stretch.test J p) L ≠ ⊥ := by
  obtain ⟨C,_,⟨i,y,ne⟩,hq,_⟩ := hf
  intro hz
  rw [hz] at hq
  exact ne (injective B (C := C) (fun x => hq x) i y)

theorem criterion_grid (B : Bipartite Ω J) (ha : ∃ a, 0 < (p a).rest)
    (hl : h ∈ L) (hn : h ≠ 0) :
    Rival J p L ↔ ∃ τ, 0 < τ ∧ grid L τ ∧ Feasible J p L (lattice τ) := by
  rw [criterion B ha hl hn]
  constructor
  · intro hf
    have hw := nontrivial B.toIncidence hf
    rw [quiet_eq_span (Stretch.split J p).symm hl hn] at hw
    obtain ⟨τ,hp,g⟩ := positive_grid hl hn hw
    exact ⟨τ,hp,g,by rwa [← spectrum_eq g hp]⟩
  · rintro ⟨τ,hp,g,hf⟩
    rwa [spectrum_eq g hp]

assert_kernel_only Rival
assert_kernel_only Feasible
assert_kernel_only criterion
assert_kernel_only nontrivial
assert_kernel_only criterion_grid
end Graph
end TetraStereo.Engine.RingSaddle.Passage
end
