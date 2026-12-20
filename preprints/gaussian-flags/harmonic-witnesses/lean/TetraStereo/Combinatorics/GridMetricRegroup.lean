import TetraStereo.Combinatorics.GridMetricContraction
import TetraStereo.Combinatorics.GridMetricHomogeneous

/-! A nonexpanding copy operation that preserves the distance of one
pair necessarily preserves its sum. No assumption on the independence
of the two readings within a copy is required. -/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedOrbit SignedSelection Replication
noncomputable section

variable {S : Rules} {ι : Type} {b : ι → Finset ℕ} {X Y : ι → Flag (termRank S)}
local notation "G" => realized S

theorem regroup_mean (h : Output S) (u : ∀ i, Based (b i) (X i)) (v : ∀ i, Based (b i) (Y i))
    (x : ∀ i, average (X i) = 0) (y : ∀ i, average (Y i) = 0)
    {l : List ι} (d : l.Pairwise fun i j => Disjoint (b i) (b j)) (hl : 0 < l.length)
    (e : ∀ i, sq (G) (X i) (Y i) = sq (G) (mean X l) (mean Y l)) :
    mean (fun i => plus (G) (X i) (Y i)) l = plus (G) (mean X l) (mean Y l) := by
  have center (i : ι) : average (plus (G) (X i) (Y i)) = 0 := by
    rw [average_add,x,y,add_zero]
  have place (i : ι) := (u i).plus (v i)
  apply sum_forced
  · rw [scale_mean]
    exact mean_contracts h place (fun i => (u i).scale 2) center
      (fun i => center_scale (x i) 2) d hl (fun i => (plus_left _ _ _).trans (e i) |>.le)
  · rw [scale_mean]
    exact mean_contracts h place (fun i => (v i).scale 2) center
      (fun i => center_scale (y i) 2) d hl (fun i => (plus_right _ _ _).trans (e i) |>.le)

variable (h : Output S) (P : Placement) (k : Fin P.count)

def sendFlag (A : Flag (termRank S)) (i : Fin (P.copies k)) :=
  act (R := S) ⟨rename (P.send ⟨k,i⟩),h.action _⟩ A

def wholeMean (A : Flag (termRank S)) :=
  mean (sendFlag h P k A) (List.ofFn (id : Fin (P.copies k) → _))

structure Whole (A : Flag (termRank S)) : Prop where
  based : ∀ i, Based (P.target ⟨k,i⟩) (sendFlag h P k A i)
  center : ∀ i, average (sendFlag h P k A i) = 0
  paired : Copies P A (wholeMean h P k A)

namespace Whole
variable {P k h} {A B : Flag (termRank S)}

theorem atSum (a : Whole h P k A) (c : Whole h P k B) :
    wholeMean h P k (plus (G) A B) = plus (G) (wholeMean h P k A) (wholeMean h P k B) := by
  have d : (List.ofFn (id : Fin (P.copies k) → _)).Pairwise
      (fun i j => Disjoint (P.target ⟨k,i⟩) (P.target ⟨k,j⟩)) := by
    have nd := List.nodup_ofFn.mpr (Function.injective_id (α := Fin (P.copies k)))
    exact nd.imp (fun {i j} (e : i ≠ j) => P.fresh (fun eq => e (by simpa using eq)))
  have e (i) : sq (G) (sendFlag h P k A i) (sendFlag h P k B i) =
      sq (G) (wholeMean h P k A) (wholeMean h P k B) := by
    rw [← Copies.distance h a.paired c.paired]
    exact (rigid (R := S) ⟨rename (P.send ⟨k,i⟩),h.action _⟩).iso A B
  have m := regroup_mean h a.based c.based a.center c.center d
    (by rw [List.length_ofFn]; exact P.positive k) e
  unfold wholeMean
  rw [show sendFlag h P k (plus (G) A B) =
    fun i => plus (G) (sendFlag h P k A i) (sendFlag h P k B i) from funext fun i => act_add _ _ _]
  exact m

theorem add (a : Whole h P k A) (c : Whole h P k B) : Whole h P k (plus (G) A B) where
  based i := by rw [sendFlag,act_add]; exact (a.based i).plus (c.based i)
  center i := by
    rw [sendFlag,act_add,average_add]
    exact (congrArg₂ (· + ·) (a.center i) (c.center i)).trans (zero_add _)
  paired := by rw [atSum a c]; exact a.paired.plus c.paired

#print axioms regroup_mean
#print axioms atSum
#print axioms add
end Whole
end
end Graviterra.GridMetric
