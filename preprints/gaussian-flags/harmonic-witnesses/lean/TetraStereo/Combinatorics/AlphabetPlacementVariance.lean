import TetraStereo.Combinatorics.AlphabetPlacementSpectrum

/-!
# The exact degeneracy criterion and independence of the time list

A single nonzero pair separation contributes strictly positive mass to
the variance. Arbitrary additional calendar dates do not change the flag.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet Fintype Real Expression GridMetric Replication
open scoped Classical
noncomputable section
variable {A X : Type} [Fintype A] {v : ℝ → A → X} {first : ℝ} {S T : Finset ℝ}

def pathEnergy (v : ℝ → A → X) := spectrum v (fun r => r^2)

def ZeroPath (v : ℝ → A → X) : Prop :=
  ∀ a b, a ≠ b → ∀ t, v t a ≠ v t b ↔ t ≤ 0

namespace LossPath
variable (h : LossPath v first)
include h

omit [Fintype A] in
theorem zeroBoundary : ZeroPath v ↔ ∀ a b, a ≠ b → boundary v a b = 0 := by
  constructor
  · intro z a b ne
    exact le_antisymm ((z _ _ ne _).mp ((h.last ne _).mpr le_rfl))
      ((h.last ne _).mp ((z _ _ ne _).mpr le_rfl))
  · intro eq a b ne t
    rw [h.last ne t,eq a b ne]

theorem energyZero (z : ZeroPath v) : pathEnergy v = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro k hk
  obtain ⟨b,ne,e⟩ := h.clockOccurs a hk
  simp [e,h.zeroBoundary.mp z _ _ ne]

theorem energyPos (z : ¬ ZeroPath v) : 0 < pathEnergy v := by
  rw [h.zeroBoundary] at z
  push Not at z
  obtain ⟨b,a,ne,r⟩ := z
  obtain ⟨k,hk,e⟩ := h.detects ne
  have nonneg (x : A) (j : ℕ) (hj : j ∈ Finset.Ico 1 (card A)) :
      0 ≤ weight (card A) j * clock v x j ^ 2 :=
    mul_nonneg (weight_pos hj).le (sq_nonneg _)
  refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg (nonneg x)) ?_
  refine ⟨a,Finset.mem_univ _,Finset.sum_pos' (nonneg a) ⟨k,hk,?_⟩⟩
  rw [e]
  exact mul_pos (weight_pos hk) (sq_pos_of_ne_zero r)

theorem exactEnergy [Nonempty A] (s : Schedule S) (u : Schedule T) (cs : Covers S v)
    (ct : Covers T v) {b : ℝ} (early : b ≤ first) :
    gram (overlap v b) s.form u.form = pathEnergy v := by
  rw [h.gramSpectrum early]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨x,ne,e⟩ := h.clockOccurs a hk
  simp only [e,Schedule.form,s.exactAt _ (cs.last h ne),u.exactAt _ (ct.last h ne),
    _root_.sq]

theorem invariant [Nonempty A] {L : Type} [CompleteLattice L] {R : Rank L} {G : Geometry R}
    (m : ChainReading G (overlap v first)) (s : Schedule S) (u : Schedule T)
    (cs : Covers S v) (ct : Covers T v) (n : ℕ) :
    m.read (s.form.normed n) = m.read (u.form.normed n) := by
  apply (sq_sep G _ _).mp
  rw [m.distance,gramNorm,gramNorm,gramNorm,h.exactEnergy s s cs cs le_rfl,
    h.exactEnergy u u ct ct le_rfl,h.exactEnergy s u cs ct le_rfl]
  ring

end LossPath
#print axioms LossPath.zeroBoundary
#print axioms LossPath.energyZero
#print axioms LossPath.energyPos
#print axioms LossPath.exactEnergy
#print axioms LossPath.invariant
end
end Graviterra.AlphabetPlacement
