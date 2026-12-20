import TetraStereo.Combinatorics.AlignIndependence
import TetraStereo.Combinatorics.PassageSeries

/-! # Independence of the entire limiting rational language

Support placements can depend on the pair of disjoint source blocks.
They need only work eventually for each used letter. There is no support
hypothesis at zero limiting variance.
-/
namespace Graviterra.Passage.Series
open Filter RankForcing RankForcing.Table GridMetric
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Series h ι) (owns : Finset ℕ → ι → Prop)

def ownCut (b : Finset ℕ) (i : ι × ℚ) := owns b i.1

/-- One choice of placements per pair of disjoint blocks is enough.
Even their underlying bit sets may change at every outer stage. -/
def PlacedOn (b : Finset ℕ) (p : ℕ → Finset ℕ) : Prop :=
  ∀ i, owns b i → X.var i ≠ 0 → ∀ᶠ k in atTop, Based (p k) (X.value k i)

theorem leaves {n : ℕ} {b : Finset ℕ} {p : ℕ → Finset ℕ}
    (placed : X.PlacedOn owns b p)
    (a : Term (ι × ℚ) n) (ok : BlockProgram.onBlock (ownCut owns) b a) :
    ∀ᶠ k in atTop, OnLeaves
      (fun i : ι × ℚ => Moving (fun _ => p k) ((X.used k i.1).cut i.2)) a := by
  induction a with
  | zero | all => exact Eventually.of_forall fun _ => trivial
  | gen i =>
    by_cases z : X.var i.1 = 0
    · refine Eventually.of_forall fun k => ?_
      change Block (p k) ((X.used k i.1).cut i.2)
      rw [used,if_pos z]
      change Block (p k) (if (i.2:ℝ) ≤ 0 then ⊤ else ⊥ :
        (Term.universal S).seqTable.family 1)
      split
      · exact blockFull
      · exact blockZero
    filter_upwards [placed i.1 ok z] with k e
    change Block (p k) ((X.used k i.1).cut i.2)
    rw [X.active _ z]
    exact e _
  | meet _ _ l r | join _ _ l r => exact (l ok.1).and (r ok.2)
  | push _ _ u | pull _ _ u => exact u ok

set_option maxHeartbeats 600000 in
theorem exact_independence (placement : ∀ b c : Finset ℕ, Disjoint b c →
    ∃ p q : ℕ → Finset ℕ, (∀ᶠ k in atTop, Disjoint (p k) (q k)) ∧
      X.PlacedOn owns b p ∧ X.PlacedOn owns c q) :
    BoxTerms.Independent (BlockProgram.products (ownCut owns)) X.target := by
  rintro ⟨m,a⟩ ⟨n,e⟩ _ ⟨⟨b,c,d,l,r⟩,rfl⟩
  obtain ⟨p,q,z,u,v⟩ := placement b c d
  refine limit_cut_product (Λ := ι × ℚ) h (fun k i => X.used k i.1)
    (fun _ i => (i.2:ℝ)) a e ?_
  filter_upwards [z,X.leaves owns u a l,X.leaves owns v e r] with k dis x y
  exact ⟨fun _ => p k,fun _ => q k,fun _ => dis,x,y⟩

#print axioms leaves
#print axioms exact_independence
end
end Graviterra.Passage.Series
