import TetraStereo.Combinatorics.SupportAliases
import TetraStereo.Combinatorics.PassageAll

/-! # Exact independence from asymptotically local representatives

On the universal bounded family even the original samples need not
be supported on the assigned bits. A vanishing metric error from
a local representative suffices. This includes the median cut of
a sample with zero limiting radius.
-/
namespace Graviterra.Passage.Sample
open Filter Topology RankForcing GridMetric
open scoped NNReal
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S}
  (p : Finset ℕ → ℕ → Finset ℕ)
local notation "X" => universeOf h
local notation "E" => realized S
local notation "readout" => Series.reading (Family.series (universeOf h))

def localTo (b : Finset ℕ) (a : Sample h) : Prop :=
  ∀ᶠ k in along, Based (p b k) (a.atStage k)

def near (b : Finset ℕ) (a : Sample h) : Prop :=
  ∃ c : Sample h, localTo p b c ∧
    Tendsto (fun k => sq (E) (c.atStage k) (a.atStage k)) along (𝓝 0)

theorem near_iff (b : Finset ℕ) (a : Sample h) :
    near p b a ↔ (X).series.representedOn (localTo p) b a := by
  unfold near Series.representedOn
  simp only [same_point]

variable (h) in
theorem near_independence (dis : ∀ b c : Finset ℕ, Disjoint b c →
    ∀ᶠ k in along, Disjoint (p b k) (p c k)) :
    BoxTerms.Independent (BlockProgram.products (Series.ownCut (near p))) (X).series.target ∧
    BoxTerms.Independent (BlockProgram.products (Series.ownReal (near p))) (X).series.realRules := by
  have exactPlace : (X).Placements (localTo p) := fun b c d =>
    ⟨p b,p c,dis b c d,fun _ u _ => u,fun _ u _ => u⟩
  have u := (X).series.represented_independence (localTo p) ((X).exact_boxes _ exactPlace).1
  have e : near (h := h) p = (X).series.representedOn (localTo p) :=
    funext fun b => funext fun a => propext (near_iff p b a)
  rw [e]
  exact ⟨u,(X).series.real_independence _ u⟩

theorem near_zero (b : Finset ℕ) : near (h := h) p b (evaluate .zero) := by
  apply (near_iff _ _ _).mpr
  refine ⟨evaluate .zero,Eventually.of_forall fun k t => ?_,rfl⟩
  change Block (p b k) (if t ≤ 0 then ⊤ else ⊥ : (Term.universal S).seqTable.family 1)
  split
  · exact blockFull
  · exact blockZero

theorem near_scale {b : Finset ℕ} {a : Sample h} (c : ℝ≥0) (u : near p b a) :
    near p b (evaluate (.scaleBy c (.read a))) := by
  obtain ⟨z,l,e⟩ := (near_iff _ _ _).mp u
  apply (near_iff _ _ _).mpr
  refine ⟨evaluate (.scaleBy c (.read z)),l.mono (fun k v => v.scale _),?_⟩
  rw [read_evaluate,read_evaluate]
  simp only [Formula.run,e]

theorem near_add {b : Finset ℕ} {a e : Sample h} (u : near p b a) (v : near p b e) :
    near p b (evaluate (.add (.read a) (.read e))) := by
  obtain ⟨z,l,i⟩ := (near_iff _ _ _).mp u
  obtain ⟨w,r,j⟩ := (near_iff _ _ _).mp v
  apply (near_iff _ _ _).mpr
  refine ⟨evaluate (.add (.read z) (.read w)),(l.and r).mono (fun k t => t.1.plus t.2),?_⟩
  rw [read_evaluate,read_evaluate]
  simp only [Formula.run,i,j]

#print axioms near_iff
#print axioms near_independence
#print axioms near_zero
#print axioms near_scale
#print axioms near_add
end
end Graviterra.Passage.Sample
