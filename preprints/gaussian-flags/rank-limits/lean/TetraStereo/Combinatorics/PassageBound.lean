import TetraStereo.Combinatorics.PassageIdentity

/-! # Recovering joint ranks from one-sided bounds and marginal ranks

Approximation from below simultaneously controls a meet and a join.
Modularity then rules out any loss. We need no common probability
space for the columns.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication AlphabetPlacement
open scoped NNReal
noncomputable section
open Set
namespace Series
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Series h ι)
local notation "D" => Table.seqTable (Term.universal S)
local notation "G" => realized X.target
local notation "E" => realized S
local notation "R₀" => termRank S
local notation "R₁" => termRank X.target
local notation "F" => Table.seqTable (Term.universal X.target)

lemma lower {U : (F).family 1} {Y : ℕ → (D).family 1} (a : U ≤ X.envelope Y)
    {t : ℝ} (e : t < (R₁).r U) : ∀ᶠ k in along, t < (R₀).r (Y k) := by
  have b := RankDirected.rank_sSup (G).strict (Term.universal X.target).ascending
    (X.exists_test Y) (X.directed Y)
  obtain ⟨_,⟨_,⟨p,rfl,u⟩,rfl⟩,v,_⟩ := b.exists_between (e.trans_le ((R₁).mono a))
  rw [termSize] at v
  filter_upwards [u,(X.eval_rank p).eventually (lt_mem_nhds v)] with k c d
  exact lt_of_lt_of_le d ((R₀).mono c)

def MatchesCut (U : (F).family 1) (Y : ℕ → (D).family 1) :=
  U ≤ X.envelope Y ∧ Tendsto (fun k => (R₀).r (Y k)) along (𝓝 ((R₁).r U))

lemma squeeze_join {a b m j : ℕ → ℝ} {u v p q : ℝ}
    (ha : Tendsto a along (𝓝 u)) (hb : Tendsto b along (𝓝 v))
    (mass : q + p = u + v) (stage : ∀ k, j k + m k = a k + b k)
    (hl : ∀ t < p, ∀ᶠ k in along, t < m k) (hj : ∀ t < q, ∀ᶠ k in along, t < j k) :
    Tendsto m along (𝓝 p) := by
  refine tendsto_order.mpr ⟨hl,fun t e => ?_⟩
  obtain ⟨w,l,r⟩ := exists_between e
  have lo := hj _ (sub_lt_self q (sub_pos.mpr l))
  have hi := (ha.add hb).eventually (gt_mem_nhds (lt_add_of_pos_right _ (sub_pos.mpr r)))
  filter_upwards [lo,hi] with k h₁ h₂
  linarith only [h₁,h₂,stage k,mass]

variable {X}
lemma MatchesCut.joint {U V : (F).family 1} {Y Z : ℕ → (D).family 1}
    (a : X.MatchesCut U Y) (b : X.MatchesCut V Z) :
    Tendsto (fun k => (R₀).r (Y k ⊓ Z k)) along (𝓝 ((R₁).r (U ⊓ V))) := by
  have hi : U ⊔ V ≤ X.envelope (fun k => Y k ⊔ Z k) :=
    sup_le (a.1.trans (X.mono fun _ => le_sup_left)) (b.1.trans (X.mono fun _ => le_sup_right))
  have lo : U ⊓ V ≤ X.envelope (fun k => Y k ⊓ Z k) :=
    (inf_le_inf a.1 b.1).trans (X.meet Y Z)
  exact squeeze_join (j := fun k => (R₀).r (Y k ⊔ Z k)) a.2 b.2 ((R₁).add U V)
    (fun k => (R₀).add (Y k) (Z k)) (fun _ e => X.lower lo e) (fun _ e => X.lower hi e)

#print axioms lower
#print axioms MatchesCut.joint
end Series
end
end Graviterra.Passage
