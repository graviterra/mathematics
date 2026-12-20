import TetraStereo.Combinatorics.SampleDiagram

/-! # Mix the blocks before cutting

Each column of a matrix test can first use a finite expression in any
of the original readings. This includes a different parenthesized sum
across the source blocks for each column.
-/
namespace Graviterra.Passage.Sample
open Filter GridMetric RankForcing RankForcing.Table SignedSelection
noncomputable section
variable {S : SignedSelection.Rules} {h : Output S} {ι : Type}
local notation "Y" => Family.series (universeOf h)
local notation "G" => realized (Series.target (Family.series (universeOf h)))

def substitute (f : ι → Sample h) : Formula ι → Formula (Sample h)
  | .zero => .zero
  | .read i => .read (f i)
  | .scaleBy r a => .scaleBy r (substitute f a)
  | .add a b => .add (substitute f a) (substitute f b)

def expressionAt (f : ι → Sample h) (a : Formula ι) := evaluate (substitute f a)

theorem expression_read (f : ι → Sample h) (a : Formula ι) :
    (Y).reading (expressionAt f a) = a.run (G) (fun i => (Y).reading (f i)) := by
  rw [expressionAt,read_evaluate]
  induction a <;> simp only [substitute,Formula.run, *]

structure AllTests (f g : ι → Sample h) : Prop where
  columns : SameRanks f g
  expressions : SameRanks (expressionAt f) (expressionAt g)

variable {f g z : ι → Sample h}

theorem AllTests.trans (a : AllTests f g) (b : AllTests g z) : AllTests f z :=
  ⟨a.columns.trans b.columns,a.expressions.trans b.expressions⟩

theorem action_tests (σ : Term.rankPermutations (Y).target)
    (e : ∀ i, act σ ((Y).reading (f i)) = (Y).reading (g i)) : AllTests f g := by
  refine ⟨from_action σ e,from_action σ ?_⟩
  intro a
  rw [expression_read,expression_read]
  induction a with
  | zero => exact (rigid σ).zero
  | read i => exact e i
  | scaleBy c _ ih =>
    rw [Formula.run,Formula.run]
    exact ((rigid σ).scale c c.coe_nonneg _).trans (congrArg (scale (G) _) ih)
  | add _ _ x y => rw [Formula.run,Formula.run,act_add,x,y]

theorem copy_tests {P : ℕ → Placement}
    (e : ∀ i, ∀ᶠ k in along, Copies (P k) ((f i).atStage k) ((g i).atStage k)) :
    AllTests f g := by
  refine ⟨from_copies e,from_copies (P := P) ?_⟩
  intro a
  change ∀ᶠ k in along, Copies (P k)
    ((substitute f a).run (realized S) ((universeOf h).value k))
    ((substitute g a).run (realized S) ((universeOf h).value k))
  induction a with
  | zero => exact Eventually.of_forall fun _ => Copies.zero
  | read i => exact e i
  | scaleBy c _ ih => exact ih.mono fun _ d => d.scale c
  | add _ _ x y => exact (x.and y).mono fun _ d => d.1.plus d.2

#print axioms expression_read
#print axioms AllTests.trans
#print axioms action_tests
#print axioms copy_tests
end
end Graviterra.Passage.Sample
