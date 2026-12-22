import TetraStereo.Gaussian.Axioms
import TetraStereo.Gaussian.Spectrum

/-! All limits in one sequence, inside one coordinate presentation. -/
noncomputable section
open Filter Topology Real
namespace Gaussian.Indicator.World
open Blocks Tail Fragment Asymptotic
variable {L : Type*} [Lattice L] [OrderBot L] {W : World L}

theorem every_limit (R : W.Restrictions) :
    ∃ F : ℕ → ℝ → L, (∀ i, Antitone (F i)) ∧
      (∀ i a, W.d (F i a) = upper a) ∧
      (∀ i j, i ≠ j → ∀ a b, W.d (F i a ⊓ F j b) = upper a * upper b) ∧
      ∀ α : ℝ, 1 < α → α < √2 → ∀ x ∈ Set.Icc (0:ℝ) 1,
        ∃ u : ℕ → ℕ, StrictMono u ∧
          Tendsto (fun n => W.d (span F (u n) (level α (u n)))) atTop (𝓝 x) := by
  let D := W.fragment (one_cut R)
  have af (i : ℕ) : Antitone (D.A i) := (W.main (block i)).anti _ _ (Chain.pos _)
  have ag (i : ℕ) : Antitone (D.bit i) := (W.privateBit i).anti _ _ (Chain.pos 0)
  exact D.spectrum af ag

#print axioms every_limit
end Gaussian.Indicator.World
