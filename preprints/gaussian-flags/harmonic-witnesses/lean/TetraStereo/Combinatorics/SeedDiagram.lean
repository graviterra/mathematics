import TetraStereo.Combinatorics.SeedReplica

/-! Finite feasibility from geometric diagrams, prior to any
Gaussian limit. This result is conditional on realizing the diagrams. -/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection Harmonic MeasureTheory Set
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
  {T : Table U W} {μ : Bool → Measure ℝ} [∀ s, IsProbabilityMeasure (μ s)]
  {x : ℕ → Label → U 1}

/-- The harmonic rows may be atomic. This is a diagram of subspaces,
their geometric symmetries and the one-bit paired observations. -/
structure Diagram (T : Table U W) (μ : Bool → Measure ℝ) (x : ℕ → Label → U 1) where
  zero : ∀ k, T.r (T.zero k) = 0
  moments : ∀ s, Moments (μ s) 1
  sep : ∀ i, Separated T (x i)
  move : ℕ → Perm → Motion T
  act : ∀ i g l, x i (rename g l) = (move i g).f (x i l)
  bit : ℕ → ℕ → Bool → Flag U
  primitive : ∀ i j s p, x i (mark j s p) = bit i j s p
  anti : ∀ i j s, Antitone fun p => T.raw (bit i j s p)
  signs : ∀ i j s, Slots T (μ s) (weight i) (-(weight i)) (bit i j s) (bit i j (!s))

namespace Diagram
variable (D : Diagram T μ x)

abbrev rules (D : Diagram T μ x) := stages T D.zero x

omit [∀ s, IsProbabilityMeasure (μ s)] in
theorem one (i j : ℕ) (g : Perm) (s : Bool) (p : ℚ) :
    (D.rules i).r (cut g j s p) = T.r (D.bit i j s p) := by
  change T.r (x i (rename g (mark j s p))) = _
  rw [D.act,D.primitive,(D.move i g).rank]

omit [∀ s, IsProbabilityMeasure (μ s)] in
theorem two (i j : ℕ) (g : Perm) (s t : Bool) (p q : ℚ) :
    (D.rules i).r (.meet (cut g j s p) (cut g j t q)) =
      T.r (T.meet (D.bit i j s p) (D.bit i j t q)) := by
  change T.r (T.meet (x i (rename g (mark j s p))) (x i (rename g (mark j t q)))) = _
  rw [D.act,D.act,D.primitive,D.primitive,← (D.move i g).meet,(D.move i g).rank]

theorem rows : Rows D.rules μ where
  moments := D.moments
  boxes i := independent T D.zero (x i) (D.sep i)
  action i g := (D.move i g).invariant (x i) D.zero _ (D.act i g)
  marginal i g j s p := (D.one i j g s p).trans ((D.signs i j s).marginal p)
  nested := by
    intro i g j s p q le
    rw [D.two,D.one]
    exact T.congr (by rw [T.rawMeet,inf_eq_left.mpr (D.anti i j s (by exact_mod_cast le))])

theorem opposite (i : ℕ) (g : Perm) (j : ℕ) (p q : ℚ) :
    (D.rules i).r (.meet (cut g j true p) (cut g j false q)) =
      (row (μ true) (weight i) : Measure ℝ).real (Icc (p:ℝ) (-(q:ℝ))) := by
  rw [D.two]
  exact (D.signs i j true).opposite _ _

/-- A single three-bit sum, fixed at zero. Its rank is read by three
disjoint additions, with no supplied numerical error or limit. -/
structure Triple (i : ℕ) (s : Bool) where
  Z : Flag U
  sum : Total T (x i) (List.ofFn (three s)) Z
  fixed : (D.move i gate).f (Z 0) = Z 0
  axes : Slots T (rowLaw (μ s) i) (equal 3) (equal 3)
    (fun p => Z (Real.sqrt 3 * p)) (fun p => Z (Real.sqrt 3 * p))

def gateCover (s : Bool) (H : ∀ i, D.Triple i s) : GateCover D.rules s :=
  D.rows.gates s (by
    intro m _ i
    have h := gateJoin (H i).sum (D.move i gate) (D.act i gate) (H i).fixed m
    have e := (H i).axes.marginal 0
    rw [mul_zero] at e
    rw [upperTail]
    exact h.trans_eq e)

theorem finite (gates : ∀ i s, D.Triple i s) (align : ∀ P, Alignment T μ x P) :
    SignedSelection.feasible := by
  apply ofStages D.rows.boxes
  intro d hd
  cases hd with
  | relabel g a h =>
    exact sameStages (fun i => RankAction.rename_rank (R := D.rules i)
      ⟨_,D.rows.action i g⟩ a) d h
  | nested g j s p q le h => exact sameStages (fun i => D.rows.nested i g j s p q le) d h
  | marginal g j s p h =>
    apply massStages measureReal_nonneg _ d h
    simp_rw [D.rows.marginal]
    exact tails (harmonicCLT (D.moments s)) one_ne_zero _
  | opposite g j p q h =>
    apply massStages measureReal_nonneg _ d h
    simp_rw [D.opposite]
    exact interval (D.moments true) _ _
  | median s m hm h => exact (D.gateCover s (fun i => gates i s)).read hm d h
  | replica P a ha m hm h => exact (align P).read D.rows a ha hm d h

theorem select (gates : ∀ i s, D.Triple i s) (align : ∀ P, Alignment T μ x P) :
    ∃ r, Output r ∧ Pairs r := signedModel (D.finite gates align)

#print axioms finite
#print axioms select
#print axioms rows
#print axioms opposite
#print axioms gateCover
end Diagram
end
end Graviterra.Seed
