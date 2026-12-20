import TetraStereo.Combinatorics.PassageCone

/-! # The full metric of every finite expression

The energy assumptions are on the original input readings alone.
Even the stage expressions use the original columns here, including
columns whose energy vanishes only in the limit.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication AlphabetPlacement
open scoped NNReal
noncomputable section

/-- A finite expression tree. Parentheses are part of the input. -/
inductive Formula (ι : Type) where
  | zero
  | read (i : ι)
  | scaleBy (c : ℝ≥0) (a : Formula ι)
  | add (a b : Formula ι)

namespace Formula
variable {ι L : Type} [CompleteLattice L] {R : Rank L}

def run (G : Geometry R) (f : ι → Flag R) : Formula ι → Flag R
  | .zero => origin G
  | .read i => f i
  | .scaleBy c a => scale G c (run G f a)
  | .add a b => plus G (run G f a) (run G f b)

theorem stable (G : Geometry R) (f g : ℕ → ι → Flag R)
    (h : ∀ i, Tendsto (fun k => sq G (f k i) (g k i)) along (𝓝 0)) (a : Formula ι) :
    Tendsto (fun k => sq G (a.run G (f k)) (a.run G (g k))) along (𝓝 0) := by
  induction a with
  | zero => simp only [run,sq_same]; exact tendsto_const_nhds
  | read i => exact h i
  | scaleBy c _ ih =>
    simp only [run,scales_both G _ _ c c.coe_nonneg]
    simpa only [mul_zero] using ih.const_mul ((c:ℝ)^2)
  | add a b x y =>
    have e (U V : Flag R) : plus G U V = plus G V U :=
      GridMetric.Flag.ext fun _ => sumComm _ _ _
    let u k := plus G (a.run G (g k)) (b.run G (f k))
    have left : Tendsto (fun k => sq G (u k) ((a.add b).run G (f k))) along (𝓝 0) := by
      refine squeeze_zero (fun _ => cost_nonneg _ _ _) (fun k => ?_) x
      rw [sq_symm]
      exact nonexpanding G _ _ _
    have right : Tendsto (fun k => sq G (u k) ((a.add b).run G (g k))) along (𝓝 0) := by
      refine squeeze_zero (fun _ => cost_nonneg _ _ _) (fun k => ?_) y
      dsimp only [u,run]
      rw [e (a.run G (g k)),e (a.run G (g k))]
      exact nonexpanding G _ _ _
    refine sq_perturb G le_rfl ?_ left right
    simp only [sq_same]
    exact tendsto_const_nhds
end Formula

namespace Series
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Series h ι)

local notation "G" => realized X.target
local notation "E" => realized S

theorem byFormula (a : Formula ι) :
    X.Fit (a.run (G) X.reading) (fun k => a.run (E) (X.used k)) := by
  induction a with
  | zero => exact X.fit_zero
  | read i => exact X.fit_basic i
  | scaleBy c _ h => exact h.scaleBy c c.coe_nonneg
  | add _ _ u v => exact u.add v

theorem formulaPair (a b : Formula ι) :
    IsGaussian (law (G) (a.run (G) X.reading) (b.run (G) X.reading)) :=
  (X.byFormula a).gaussian (X.byFormula b)

theorem formulaDistance (a b : Formula ι) :
    Tendsto (fun k => sq (E) (a.run (E) (X.value k)) (b.run (E) (X.value k))) along
      (𝓝 (sq (G) (a.run (G) X.reading) (b.run (G) X.reading))) := by
  have u (c : Formula ι) := Formula.stable (E) X.used X.value
    (fun i => (X.originReplacement i).mono_left refines) c
  exact sq_perturb _ (cost_nonneg _ _ _)
    ((X.byFormula a).distance (X.byFormula b)) (u a) (u b)

theorem formulaIdentity (a b : Formula ι) :
    a.run (G) X.reading = b.run (G) X.reading ↔
      Tendsto (fun k => sq (E) (a.run (E) (X.value k)) (b.run (E) (X.value k))) along (𝓝 0) := by
  rw [← sq_sep (G)]
  exact ⟨fun e => e ▸ X.formulaDistance a b, fun c => tendsto_nhds_unique (X.formulaDistance a b) c⟩

#print axioms Formula.stable
#print axioms byFormula
#print axioms formulaPair
#print axioms formulaDistance
#print axioms formulaIdentity
end Series
end
end Graviterra.Passage
