import TetraStereo.Combinatorics.PassageClosed
import TetraStereo.Combinatorics.SupportSample

/-! # No loss of independence under closure on moving supports

A limit of locally representable points itself has a representative
on those bits at every stage. Exceptional indices can be filled with
the origin without changing the realization.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication
open scoped NNReal
noncomputable section

variable {S : SignedSelection.Rules} {h : SignedSelection.Output S}
local notation "E" => realized S
local notation "X" => universeOf h
local notation "G" => realized (Series.target (Family.series (universeOf h)))
local notation "readout" => Series.reading (Family.series (universeOf h))

namespace Sample
variable (p : Finset ℕ → ℕ → Finset ℕ) (b : Finset ℕ)

def everywhere (a : Sample h) := ∀ k, Based (p b k) (a.atStage k)

def localImage (h : SignedSelection.Output S) :=
  Set.range (fun a : {x : Sample h // everywhere p b x} => (universeOf h).series.reading a.val)

theorem local_complete (h : SignedSelection.Output S) :
    letI := GridMetric.metric (realized (universeOf h).series.target)
    CompleteSpace (localImage p b h) := by
  letI := GridMetric.metric (E)
  letI := GridMetric.metric (realized (universeOf h).series.target)
  exact complete_varying_range (origin (E)) (fun k => {x | x ∈ generatedHull h ∧ Based (p b k) x})
    (fun a : {x : Sample h // everywhere p b x} => a.val.atStage)
    (fun a => (universeOf h).series.reading a.val)
    (fun a k => ⟨a.val.member k,a.property k⟩) (fun a => a.val.bounded)
    (fun f m v => ⟨⟨⟨f,fun k => (m k).1,v⟩,fun k => (m k).2⟩,rfl⟩)
    (fun i j => (universeOf h).metric_limit i.val j.val)

theorem near_image (a : Sample h) : near p b a ↔ readout a ∈ localImage p b h := by
  classical
  rw [near_iff]
  constructor
  · rintro ⟨z,ok,e⟩
    let f k := if Based (p b k) (z.atStage k) then z.atStage k else origin (E)
    have same : ∀ᶠ k in along, f k = z.atStage k := ok.mono fun k u => if_pos u
    have mem (k : ℕ) : f k ∈ generatedHull h := by
      unfold f; split
      · exact z.member k
      exact Generated.zero.mem_hull
    obtain ⟨C,c⟩ := z.bounded
    have d : ∀ᶠ k in along, radius (f k) ≤ C := by
      filter_upwards [same,c] with k l r
      exact l.symm ▸ r
    let x : Sample h := ⟨f,mem,C,d⟩
    have w : everywhere p b x := by
      intro k
      change Based _ (f k)
      unfold f
      split
      next t => exact t
      intro t
      change Block (p b k) (if t ≤ 0 then ⊤ else ⊥ : (Term.universal S).seqTable.family 1)
      split
      · exact blockFull
      exact blockZero
    refine ⟨⟨x,w⟩,Eq.trans ((same_point x z).mpr ?_) e⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [same] with k l
    change 0 = sq (E) (f k) (z.atStage k)
    rw [l,sq_same]
  rintro ⟨x,e⟩
  exact ⟨x.val,Eventually.of_forall x.property,e⟩

theorem near_closure {D : Set (Sample h)} (u : ∀ a ∈ D, near p b a)
    {a : Sample h} (e : readout a ∈ generatedBy D) : near p b a := by
  letI := GridMetric.metric (G)
  apply (near_image p b a).mpr
  have closed := (completeSpace_coe_iff_isComplete.mp (local_complete p b h)).isClosed
  refine closure_minimal ?_ closed e
  rintro _ ⟨z,v,rfl⟩
  exact (near_image p b _).mp (u z v)

#print axioms local_complete
#print axioms near_image
#print axioms near_closure
end Sample
end
end Graviterra.Passage
