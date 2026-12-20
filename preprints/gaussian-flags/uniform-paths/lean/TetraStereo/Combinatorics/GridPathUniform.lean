import TetraStereo.Combinatorics.GridPathLimit

/-! # Uniform control of all joint upper rectangles

Passing a two-copy equation through a limit requires moving thresholds.
An elementary dimension bound promotes pointwise convergence to uniform
joint control whenever both sequences are uniformly Cauchy on cuts.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory Replication RankForcing.Table SignedSelection AlphabetPlacement
open scoped Topology
noncomputable section

private lemma stripGap {L : Type*} [CompleteLattice L] (R : Rank L) (A B C : L) :
    R.r (A ⊓ B) - R.r (C ⊓ B) ≤ R.r A - R.r (A ⊓ C) := by
  have u := R.mono (show A ⊓ B ⊔ A ⊓ C ≤ A from sup_le inf_le_left inf_le_left)
  have v := R.mono (show (A ⊓ B) ⊓ (A ⊓ C) ≤ C ⊓ B from
    le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right))
  linarith only [u, v, R.add (A ⊓ B) (A ⊓ C)]

lemma rectGap {L : Type*} [CompleteLattice L] (R : Rank L) (A B C D : L) :
    |R.r (A ⊓ B) - R.r (C ⊓ D)| ≤
      R.r A + R.r C - 2 * R.r (A ⊓ C) + (R.r B + R.r D - 2 * R.r (B ⊓ D)) := by
  have x := stripGap R B C D
  have y := stripGap R D C B
  have z := stripGap R C B A
  rw [inf_comm B C, inf_comm D C] at x
  rw [inf_comm B C, inf_comm D C, inf_comm D B] at y
  rw [inf_comm C A] at z
  apply abs_le.mpr
  constructor
  · linarith only [z, y, R.mono (inf_le_left (a := A) (b := C)),
      R.mono (inf_le_left (a := B) (b := D))]
  · linarith only [stripGap R A B C, x, R.mono (inf_le_right (a := A) (b := C)),
      R.mono (inf_le_right (a := B) (b := D))]

variable {S : Rules} {X Y : ℕ → Flag (termRank S)} {A B : Flag (termRank S)}

def UniformCuts (X : ℕ → Flag (termRank S)) :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t, cutGap (X i) (X j) t < ε

theorem CutsTo.uniform_tails (x : CutsTo X A) (y : CutsTo Y B)
    (u : UniformCuts X) (v : UniformCuts Y) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ p q : ℝ,
      |(law (realized S) (X i) (Y i)).real {z | p ≤ z.1 ∧ q ≤ z.2} -
        (law (realized S) A B).real {z | p ≤ z.1 ∧ q ≤ z.2}| ≤ ε := by
  obtain ⟨k,hk⟩ := u _ (half_pos he)
  obtain ⟨l,hl⟩ := v _ (half_pos he)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop l] with i ik il
  intro p q
  rw [← GridMetric.joint _ _ _ p q, ← GridMetric.joint _ _ _ p q]
  apply le_of_tendsto ((tendsto_const_nhds.sub (x.joint y p q)).abs)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop l] with j jk jl
  exact (rectGap (termRank S) _ _ _ _).trans
    ((add_lt_add (hk i ik j jk p) (hl i il j jl q)).trans_eq (add_halves ε)).le

#print axioms rectGap
#print axioms CutsTo.uniform_tails
end
end Graviterra.GridMetric
