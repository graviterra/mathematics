import TetraStereo.Combinatorics.HarmonicCoupling
import TetraStereo.Combinatorics.TermContinuity

/-! Transfer the copy estimate through every finite rational expression.
The only comparison-chart data are three scalar equalities per mark.
There is no assumed joint probability model of all marks. -/
namespace Graviterra.Harmonic
open MeasureTheory Filter Set RankForcing
open scoped Topology
noncomputable section
variable {Λ : Type} {μ : Λ → Measure ℝ} [∀ l, IsProbabilityMeasure (μ l)]
  {U : ℕ → Type} {W : Type*} [AddCommGroup W] [Module ℚ W]

structure Compare (μ : Λ → Measure ℝ) [∀ l, IsProbabilityMeasure (μ l)]
    (T : ℕ → Table U W) (x y : ℕ → Λ → U 1) where
  level : Λ → ℝ
  copies : Λ → ℕ
  pos : ∀ l, 0 < copies l
  original : ∀ n l, (T n).r (x n l) =
    (row (μ l) (weight n) : Measure ℝ).real (Ici (level l))
  copied : ∀ n l, (T n).r (y n l) =
    (row (row (μ l) (weight n) : Measure ℝ) (equal (copies l)) : Measure ℝ).real (Ici (level l))
  overlap : ∀ n l, (T n).r ((T n).meet (x n l) (y n l)) =
    (coupling (μ l) (n+1) (copies l)).real {z | level l ≤ z.1 ∧ level l ≤ z.2}

variable {T : ℕ → Table U W} {x y : ℕ → Λ → U 1}

theorem Compare.close (C : Compare μ T x y) (mom : ∀ l, Moments (μ l) 1) (l : Λ) :
    Tendsto (fun n => (T n).d (x n l) (y n l)) atTop (𝓝 0) := by
  apply (copyDistance (mom l) (C.level l) (C.pos l)).congr'
  refine Eventually.of_forall fun n => ?_
  have meet : (T n).r ((T n).meet (y n l) (x n l)) =
      (T n).r ((T n).meet (x n l) (y n l)) :=
    (T n).congr (by rw [(T n).rawMeet,(T n).rawMeet,inf_comm])
  dsimp only
  unfold Table.d Table.loss
  rw [meet,C.original,C.copied,C.overlap]
  ring

theorem Compare.terms (C : Compare μ T x y) (mom : ∀ l, Moments (μ l) 1) {m : ℕ}
    (a : Term Λ m) :
    Tendsto (fun n => (T n).r ((T n).run (x n) a) - (T n).r ((T n).run (y n) a))
      atTop (𝓝 0) :=
  Table.transport _ _ _ (C.close mom) a

#print axioms Compare.close
#print axioms Compare.terms
end
end Graviterra.Harmonic
