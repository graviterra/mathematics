import TetraStereo.Combinatorics.SampleAction
import TetraStereo.Combinatorics.GridMetricRegroup

/-! # Finite normalized sums commute with sample passage

The same parenthesized expression is evaluated on every raw stage and
on the limit readings. For a moving placement only the copy count of
the chosen block has to stay fixed. This result requires no independence
between the entries of a list.
-/
namespace Graviterra.Passage.Sample
open RankForcing RankForcing.Table GridMetric Replication SignedSelection SignedOrbit
noncomputable section
variable {ι : Type} {L : Type} [CompleteLattice L] {R : Rank L}
  {S : SignedSelection.Rules} {h : SignedSelection.Output S}
local notation "Z" => realized (Series.target (Family.series (universeOf h)))
local notation "readout" => Series.reading (Family.series (universeOf h))

/-- The ordering and bracketing of the grid sum, in any reading geometry. -/
def sumList (G : Geometry R) (F : ι → Flag R) : List ι → Flag R
  | [] => origin G
  | i :: l => plus G (F i) (sumList G F l)

def normalized (G : Geometry R) (F : ι → Flag R) (l : List ι) :=
  scale G (Real.sqrt l.length)⁻¹ (sumList G F l)

theorem normalized_eq (F : ι → Flag (termRank S)) (l : List ι) :
    normalized (realized S) F l = GridMetric.mean F l := by
  have e : sumList (realized S) F l = iter F l := by
    induction l with
    | nil => rfl
    | cons _ _ u => rw [sumList,iter,u]
  rw [normalized,GridMetric.mean,e]

private def expression {J : Type} (F : ι → J) : List ι → Formula J
  | [] => .zero
  | i :: l => .add (.read (F i)) (expression F l)

private theorem run_sum {J : Type} (G : Geometry R) (x : J → Flag R)
    (F : ι → J) (l : List ι) :
    (expression F l).run G x = sumList G (fun i => x (F i)) l := by
  induction l with
  | nil => rfl
  | cons _ _ u => rw [expression,Formula.run,Formula.run,sumList,u]

def meanOf (F : ι → Sample h) (l : List ι) : Sample h :=
  evaluate (.scaleBy ⟨(Real.sqrt l.length)⁻¹,by positivity⟩ (expression F l))

theorem meanOf_stage (F : ι → Sample h) (l : List ι) (k : ℕ) :
    (meanOf F l).atStage k = GridMetric.mean (fun i => (F i).atStage k) l := by
  rw [← normalized_eq]
  exact congrArg (scale (realized S) (Real.sqrt l.length)⁻¹)
    (run_sum (realized S) (fun a : Sample h => a.atStage k) F l)

theorem meanOf_read (F : ι → Sample h) (l : List ι) :
    readout (meanOf F l) = normalized (Z) (fun i => readout (F i)) l := by
  rw [meanOf,read_evaluate,Formula.run,run_sum]
  rfl

variable (P : ℕ → Placement) (b : ∀ k, Fin (P k).count)
  {q : ℕ} (e : ∀ k, (P k).copies (b k) = q)

def copyPerm (i : Fin q) (k : ℕ) : Perm :=
  (P k).send ⟨b k,Fin.cast (e k).symm i⟩

def replicate (a : Sample h) : Sample h :=
  meanOf (fun i => turn h (copyPerm P b e i) a) (List.ofFn (id : Fin q → _))

private theorem cast_mean {m n : ℕ} (d : m = n) (F : Fin m → Flag (termRank S)) :
    GridMetric.mean (fun i => F (Fin.cast d.symm i)) (List.ofFn (id : Fin n → _)) =
      GridMetric.mean F (List.ofFn (id : Fin m → _)) := by
  subst n
  rfl

theorem replicate_stage (a : Sample h) (k : ℕ) :
    (replicate P b e a).atStage k = wholeMean h (P k) (b k) (a.atStage k) := by
  rw [replicate,meanOf_stage]
  exact cast_mean (e k) (sendFlag h (P k) (b k) (a.atStage k))

theorem replicate_read (a : Sample h) :
    readout (replicate P b e a) =
      normalized (Z) (fun i => act (action h (copyPerm P b e i)) (readout a))
        (List.ofFn (id : Fin q → _)) := by
  rw [replicate,meanOf_read]
  simp only [action_read]

#print axioms normalized_eq
#print axioms meanOf_stage
#print axioms meanOf_read
#print axioms replicate_stage
#print axioms replicate_read
end
end Graviterra.Passage.Sample
