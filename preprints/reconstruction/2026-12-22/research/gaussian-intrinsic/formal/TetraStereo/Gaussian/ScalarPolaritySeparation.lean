import TetraStereo.Gaussian.ScalarPolarityCurves
import TetraStereo.Gaussian.ScalarNegativeGap

/-!
# Graviterra — a self-adjoint assignment on a non-self-dual diagram

The five-copy assignment is self-adjoint for the very same polarity
that preserves all Gaussian observations. The two-gate diagram cannot
be invariant under this polarity. More generally a two-sided perfect
pairing making the assignment self-adjoint must fail at least one of
the two diagram inclusions.
-/

noncomputable section
namespace Graviterra.Gaussian.Polarity

open Hat Shear ScalarTerms ScalarTable ScalarIteration ScalarIteration.Negative Cycle

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

theorem mask_adjoint {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (s : Finset I) :
    Adjoint (form I u hu) (mask u hu s) (mask u hu s) := by
  let e : Selector I := fun i => if i ∈ s then some i else none
  intro a b
  refine Grid.lifted_adjoint (stages I u hu) (frameStage u hu e) (frameStage u hu e) ?_ a b
  intro n x y
  change (∑ i, basic (depth n) (slots n) ((e i).elim 0 x) (y i)) =
    ∑ i, basic (depth n) (slots n) (x i) ((e i).elim 0 y)
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [e,h]

open Cycle.Fork (Five candidate candidate_graph candidate_keeps gap)

theorem candidate_adjoint :
    Adjoint (form Five u hu) (candidate u hu) (candidate u hu) := by
  intro x y
  let A := mask (I := Five) u hu {0}
  let B := mask (I := Five) u hu {1}
  change form Five u hu (A x + B x + B x) y = form Five u hu x (A y + B y + B y)
  simp only [_root_.map_add,AddMonoidHom.add_apply]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (mask_adjoint u hu {0} x y)
    (mask_adjoint u hu {1} x y)) (mask_adjoint u hu {1} x y)

variable [Module ℚ (V Five u hu)]

theorem obstruction {G : Type} [AddCommGroup G] {b : V Five u hu →+ V Five u hu →+ G}
    (hb : Perfect b) (hc : Perfect b.flip) (h : Adjoint b (candidate u hu) (candidate u hu)) :
    ¬ (Reflect b (Fork.tests u hu).completed (Fork.tests u hu).completed ∧
      Reflect b.flip (Fork.tests u hu).completed (Fork.tests u hu).completed) := by
  rintro ⟨r,s⟩
  have e := adjoint_law (Fork.tests u hu).inside (Fork.tests u hu).closed
    (Fork.tests u hu).linear (candidate_graph u hu) (candidate_keeps u hu)
    hb hc r s (candidate_graph u hu) h
  obtain ⟨a,c⟩ := gap u hu
  rw [e] at c
  linarith only [a,c]

theorem two_gates :
    ¬ Reflect (form Five u hu) (Fork.tests u hu).completed (Fork.tests u hu).completed := by
  intro h
  apply obstruction u hu (perfect Five u hu) (reverse_perfect Five u hu)
    (candidate_adjoint u hu)
  refine ⟨h,?_⟩
  intro J _ P hp
  rw [polar]
  exact h hp

#print axioms mask_adjoint
#print axioms candidate_adjoint
#print axioms obstruction
#print axioms two_gates

end Graviterra.Gaussian.Polarity
end
