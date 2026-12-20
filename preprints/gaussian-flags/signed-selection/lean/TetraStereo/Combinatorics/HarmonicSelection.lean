import TetraStereo.Combinatorics.SignedStages

/-! From single-mark comparisons at the harmonic stages to simultaneous
satisfaction of the signed rank tests. No limiting joint distribution
of three or more marks is used. -/
namespace Graviterra.SignedSelection
open RankForcing SignedOrbit RankClauses BoxTerms Filter MeasureTheory
  ProbabilityTheory Harmonic Set
open scoped Topology
noncomputable section
variable {n : ℕ} {R : ℕ → Rules} {P : Placement} {m : ℕ}

theorem upTo.add {x y : ℕ → ℝ} {a b : ℝ} (u : upTo x a) (v : upTo y b) :
    upTo (fun i => x i + y i) (a+b) := by
  intro ε he
  filter_upwards [u _ (half_pos he),v _ (half_pos he)] with i hi hj
  linarith

theorem costBound {e : ℕ → Label → ℝ}
    (h : ∀ l, upTo (fun i => (m:ℝ)^2 * e i l)
      ((P.plan.rows l).length * (1 + (m:ℝ)))) (a : Term Label n) :
    upTo (fun i => (m:ℝ)^2 * Table.cost (e i) a)
      (CopyGrid.copies P.plan a * (1 + (m:ℝ))) := by
  induction a with
  | gen l => exact h l
  | all | zero =>
    intro ε he
    exact Eventually.of_forall fun i => by simp [Table.cost,CopyGrid.copies,he.le]
  | meet a b u v | join a b u v =>
    simpa only [Table.cost,CopyGrid.copies,Nat.cast_add,add_mul,mul_add ((m:ℝ)^2)] using u.add v
  | push t a u | pull t a u => exact u

/-- The rows may depend on the experiment. The original and the copied
readings live in a common table for this test. The mesh cost is requested
only one mark at a time. -/
structure Comparison (R : ℕ → Rules) (P : Placement) (a : Term Label n) (m : ℕ) where
  U : ℕ → Type
  W : Type
  [group : AddCommGroup W]
  [module : Module ℚ W]
  T : ℕ → Table U W
  μ : Label → Measure ℝ
  [prob : ∀ l, IsProbabilityMeasure (μ l)]
  moments : ∀ l, Moments (μ l) 1
  x : ℕ → Label → U 1
  y : ℕ → Label → U 1
  z : ℕ → Label → U 1
  coupling : Compare μ T x y
  original : ∀ i, (T i).r ((T i).run (x i) a) = (R i).r a
  mesh : ∀ i, (T i).r ((T i).run (z i) a) = (R i).r (CopyGrid.replace P.plan m a)
  error : ∀ l, upTo (fun i => (m:ℝ)^2 * (T i).d (y i l) (z i l))
    ((P.plan.rows l).length * (1+(m:ℝ)))

attribute [instance] Comparison.group Comparison.module Comparison.prob

theorem Comparison.read {a : Term Label n} (C : Comparison R P a m)
    (d) (hd : d ∈ CopyGrid.tests P.plan a m) : good R d := by
  apply nearStages _ d hd
  intro ε he
  have lim := (C.coupling.terms C.moments a).const_mul ((m:ℝ)^2)
  let e := fun i l => (C.T i).d (C.y i l) (C.z i l)
  have u := costBound (m := m) (P := P) (e := e) C.error a
  filter_upwards [Metric.tendsto_nhds.mp lim _ (half_pos he),u _ (half_pos he)] with i hi hu
  rw [Real.dist_eq,mul_zero,sub_zero,abs_lt] at hi
  have g := ((C.T i).rBound _ _).trans ((C.T i).budget (C.y i) (C.z i) (e i)
    (fun _ => le_rfl) a)
  have lo := mul_le_mul_of_nonneg_left (abs_le.mp g).1 (sq_nonneg (m:ℝ))
  have up := mul_le_mul_of_nonneg_left (abs_le.mp g).2 (sq_nonneg (m:ℝ))
  rw [← C.original,← C.mesh,abs_le]
  push_cast
  constructor <;> linarith only [hi,hu,lo,up]

structure Input (R : ℕ → Rules) where
  μ : Bool → Measure ℝ
  [prob : ∀ s, IsProbabilityMeasure (μ s)]
  moments : ∀ s, Moments (μ s) 1
  boxes : ∀ i, Independent disjointBoxes (R i)
  action : ∀ i g, rename g ∈ Term.rankPermutations (R i)
  nested : ∀ i g j s p q, p ≤ q →
    (R i).r (.meet (cut g j s q) (cut g j s p)) = (R i).r (cut g j s q)
  marginal : ∀ i g j s p, (R i).r (cut g j s p) =
    (row (μ s) (weight i) : Measure ℝ).real (Ici (p:ℝ))
  opposite : ∀ i g j p q, (R i).r (.meet (cut g j true p) (cut g j false q)) =
    (row (μ true) (weight i) : Measure ℝ).real (Icc (p:ℝ) (-(q:ℝ)))
  gates : ∀ s, GateCover R s
  replica : ∀ (P : Placement) {k : ℕ} (a : Term Label k), P.applies a →
    ∀ m : ℕ, 0 < m → Comparison R P a m

attribute [instance] Input.prob

theorem Input.feasible (S : Input R) : SignedSelection.feasible := by
  apply ofStages S.boxes
  intro d hd
  cases hd with
  | relabel g a h =>
    exact sameStages (fun i => RankAction.rename_rank (R := R i) ⟨_,S.action i g⟩ a) d h
  | nested g j s p q le h => exact sameStages (fun i => S.nested i g j s p q le) d h
  | marginal g j s p h =>
    apply massStages measureReal_nonneg _ d h
    simp_rw [S.marginal]
    exact tails (harmonicCLT (S.moments s)) one_ne_zero _
  | opposite g j p q h =>
    apply massStages measureReal_nonneg _ d h
    simp_rw [S.opposite]
    exact interval (S.moments true) _ _
  | median s m hm h => exact (S.gates s).read hm d h
  | replica P a ha m hm h => exact (S.replica P a ha m hm).read d h

theorem fromHarmonic (S : Input R) : ∃ r, Output r ∧ Pairs r :=
  signedModel S.feasible

#print axioms costBound
#print axioms Comparison.read
#print axioms Input.feasible
#print axioms fromHarmonic
end
end Graviterra.SignedSelection
