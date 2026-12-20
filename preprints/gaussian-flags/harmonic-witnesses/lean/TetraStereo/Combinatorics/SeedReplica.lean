import TetraStereo.Combinatorics.SeedAligned

/-! Full finite-term comparison by transporting a single geometric
alignment through nested matrix operations on its domain. -/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection RankClauses CopyGrid MeasureTheory Filter
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
  {T : Table U W} {μ : Bool → Measure ℝ} [∀ s, IsProbabilityMeasure (μ s)]
  {P : Placement} {m n : ℕ} {x : ℕ → Label → U 1}

theorem supportedCost {e : ℕ → Label → ℝ}
    (h : ∀ l, owns P l → upTo (fun i => (m:ℝ)^2 * e i l)
      ((P.plan.rows l).length * (1 + (m:ℝ)))) (a : Term Label n) (ha : P.applies a) :
    upTo (fun i => (m:ℝ)^2 * Table.cost (e i) a)
      (copies P.plan a * (1 + (m:ℝ))) := by
  induction a with
  | gen l => exact h l ha
  | all | zero =>
    intro ε he
    exact Eventually.of_forall fun i => by simp [Table.cost,copies,he.le]
  | meet a b u v | join a b u v =>
    simpa only [Table.cost,copies,Nat.cast_add,add_mul,mul_add ((m:ℝ)^2)] using
      (u ha.1).add (v ha.2)
  | push t a u | pull t a u => exact u ha

structure Alignment (T : Table U W) (μ : Bool → Measure ℝ) (x : ℕ → Label → U 1)
    (P : Placement) where
  motion : ℕ → Motion T
  chart : ∀ l, owns P l → ∀ i, Aligned T (μ l.sign) (x i) (motion i) P l i

theorem Alignment.read {hz : ∀ k, T.r (T.zero k) = 0} (S : Alignment T μ x P)
    (h : Rows (stages T hz x) μ) (a : Term Label n) (ha : P.applies a) (hm : 0 < m)
    (d : Clause Label) (hd : d ∈ tests P.plan a m) : good (stages T hz x) d := by
  apply nearStages _ d hd
  let y := fun i l => (S.motion i).f (x i l)
  let z := fun i l => T.run (x i) (cells P.plan m l)
  let e := fun i l => T.d (y i l) (z i l)
  have c := supportedCost (m := m) (P := P) (e := e)
    (fun l hl => moved (g := S.motion) h hl hm (S.chart l hl)) a ha
  intro ε he
  filter_upwards [c ε he] with i hi
  have b := (T.rBound _ _).trans (T.budget (y i) (z i) (e i) (fun _ => le_rfl) a)
  have r : T.r (T.run (y i) a) = (stages T hz x i).r a :=
    (congrArg (fun v => T.r v) ((S.motion i).run (x i) a)).trans ((S.motion i).rank _)
  have s : T.r (T.run (z i) a) = (stages T hz x i).r (replace P.plan m a) :=
    congrArg (fun v => T.r v) (substitution T (x i) P.plan m a)
  rw [r,s,abs_sub_comm] at b
  push_cast
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)*m),← sq]
  exact (mul_le_mul_of_nonneg_left b (sq_nonneg (m:ℝ))).trans hi

#print axioms Alignment.read
end
end Graviterra.Seed
