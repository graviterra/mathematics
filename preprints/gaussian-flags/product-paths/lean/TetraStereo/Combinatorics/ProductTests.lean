import TetraStereo.Combinatorics.SampleExpressions
import TetraStereo.Combinatorics.ProductSum

/-! # Regrouping columns before an arbitrary matrix test

Allow each new column to be any finite formula in the old columns.
Flattening a nested expression keeps all rational or real thresholds,
rational matrix coefficients and parentheses. As a special case we can sum each
dependent row in its own order and scale it by its own nonnegative weight.
Rows need not be disjoint and the lists may be empty or have repetitions.
-/
namespace Graviterra.Passage.Sample
open RankForcing RankForcing.Table SignedSelection GridMetric
open scoped NNReal
noncomputable section
variable {S : SignedSelection.Rules} {h : Output S} {ι κ : Type}
local notation "Z" => realized (Series.target (Family.series (universeOf h)))
local notation "readout" => Series.reading (Family.series (universeOf h))

private theorem twice {T : Type} {n : ℕ} (r : κ → ι) (f : ι → Sample h)
    (a : Term (κ × T) n) :
    (a.reindex (Prod.map r id)).reindex (Prod.map f id) =
      a.reindex (Prod.map (fun i => f (r i)) id) := by
  induction a <;> simp only [Term.reindex, *]
  rfl

section
variable {F G : ι → Sample h}

theorem SameRanks.pre (p : SameRanks F G) (r : κ → ι) :
    SameRanks (fun i => F (r i)) (fun i => G (r i)) := by
  constructor
  · intro n a
    rw [← twice r F a,← twice r G a]
    exact p.1 _
  · intro n a
    rw [← twice r F a,← twice r G a]
    exact p.2 _

theorem AllTests.by_reading (e : ∀ i, readout (F i) = readout (G i)) : AllTests F G :=
  action_tests 1 fun i => (act_one _).trans (e i)

private def nest (r : κ → Formula ι) : Formula κ → Formula ι
  | .zero => .zero
  | .read i => r i
  | .scaleBy c a => .scaleBy c (nest r a)
  | .add a b => .add (nest r a) (nest r b)

private theorem run_nest (r : κ → Formula ι) (F : ι → Sample h) (a : Formula κ) :
    (nest r a).run (Z) (fun i => readout (F i)) =
      a.run (Z) (fun j => (r j).run (Z) (fun i => readout (F i))) := by
  induction a <;> simp only [nest,Formula.run, *]

private theorem columns_via (p : AllTests F G) (r : κ → Formula ι)
    {f g : κ → Sample h}
    (a : ∀ j, readout (f j) = (r j).run (Z) (fun i => readout (F i)))
    (b : ∀ j, readout (g j) = (r j).run (Z) (fun i => readout (G i))) :
    SameRanks f g :=
  (from_reading (fun j => (a j).trans (expression_read F (r j)).symm)).trans
    ((p.expressions.pre r).trans
      (from_reading fun j => (expression_read G (r j)).trans (b j).symm))

theorem AllTests.from_formulas (p : AllTests F G) (r : κ → Formula ι)
    {f g : κ → Sample h}
    (a : ∀ j, readout (f j) = (r j).run (Z) (fun i => readout (F i)))
    (b : ∀ j, readout (g j) = (r j).run (Z) (fun i => readout (G i))) :
    AllTests f g := by
  refine ⟨columns_via p r a b,columns_via p (nest r) ?_ ?_⟩
  · intro x
    rw [expression_read,run_nest]
    exact congrArg (fun v => x.run (Z) v) (funext a)
  · intro x
    rw [expression_read,run_nest]
    exact congrArg (fun v => x.run (Z) v) (funext b)

theorem AllTests.via (p : AllTests F G) (r : κ → Formula ι) :
    AllTests (fun j => expressionAt F (r j)) (fun j => expressionAt G (r j)) :=
  p.from_formulas r (fun j => expression_read F (r j)) (fun j => expression_read G (r j))

theorem AllTests.pre (p : AllTests F G) (r : κ → ι) :
    AllTests (fun j => F (r j)) (fun j => G (r j)) :=
  p.from_formulas (fun j => .read (r j)) (fun _ => rfl) (fun _ => rfl)

end

variable {α : ι → Type} {F G : (Σ i, α i) → Sample h}

private def row (i : ι) (l : List (α i)) : Formula (Σ i, α i) :=
  l.foldr (fun j a => .add (.read ⟨i,j⟩) a) .zero

private theorem run_row (F : (Σ i, α i) → Sample h) (i : ι) (l : List (α i)) :
    (row i l).run (Z) (fun a => readout (F a)) =
      sumList (Z) (fun j => readout (F ⟨i,j⟩)) l := by
  induction l with
  | nil => rfl
  | cons j _ ih => exact congrArg (plus (Z) (readout (F ⟨i,j⟩))) ih

theorem AllTests.from_sums (p : AllTests F G) (l : ∀ i, List (α i)) {f g : ι → Sample h}
    (a : ∀ i, readout (f i) = sumList (Z) (fun j => readout (F ⟨i,j⟩)) (l i))
    (b : ∀ i, readout (g i) = sumList (Z) (fun j => readout (G ⟨i,j⟩)) (l i)) :
    AllTests f g :=
  p.from_formulas (fun i => row i (l i))
    (fun i => (a i).trans (run_row F i _).symm)
    (fun i => (b i).trans (run_row G i _).symm)

theorem AllTests.from_scaled_sums (p : AllTests F G) (l : ∀ i, List (α i)) (r : ι → ℝ≥0)
    {f g : ι → Sample h}
    (a : ∀ i, readout (f i) = scale (Z) (r i) (sumList (Z) (fun j => readout (F ⟨i,j⟩)) (l i)))
    (b : ∀ i, readout (g i) = scale (Z) (r i) (sumList (Z) (fun j => readout (G ⟨i,j⟩)) (l i))) :
    AllTests f g := by
  apply p.from_formulas (fun i => .scaleBy (r i) (row i (l i)))
  · intro i
    rw [Formula.run,run_row,a]
  · intro i
    rw [Formula.run,run_row,b]

theorem AllTests.sumRows (p : AllTests F G) (l : ∀ i, List (α i)) :
    AllTests (fun i => LossGrid.sampleSum h (fun j => F ⟨i,j⟩) (l i))
      (fun i => LossGrid.sampleSum h (fun j => G ⟨i,j⟩) (l i)) :=
  p.from_sums l (fun _ => LossGrid.sampleSum_read _ _ _) (fun _ => LossGrid.sampleSum_read _ _ _)

theorem AllTests.meanRows (p : AllTests F G) (l : ∀ i, List (α i)) :
    AllTests (fun i => meanOf (fun j => F ⟨i,j⟩) (l i))
      (fun i => meanOf (fun j => G ⟨i,j⟩) (l i)) :=
  p.from_scaled_sums l (fun i => ⟨(Real.sqrt (l i).length)⁻¹,by positivity⟩)
    (fun _ => meanOf_read _ _) (fun _ => meanOf_read _ _)

#print axioms SameRanks.pre
#print axioms AllTests.by_reading
#print axioms AllTests.from_formulas
#print axioms AllTests.via
#print axioms AllTests.pre
#print axioms AllTests.from_sums
#print axioms AllTests.from_scaled_sums
#print axioms AllTests.sumRows
#print axioms AllTests.meanRows
end
end Graviterra.Passage.Sample
