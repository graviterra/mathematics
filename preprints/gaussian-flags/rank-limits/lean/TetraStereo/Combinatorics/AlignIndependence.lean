import TetraStereo.Combinatorics.AlignRanks
import TetraStereo.Combinatorics.GridMovingCut
import TetraStereo.Combinatorics.PassageTable

/-! # Exact matrix products for aligned tables

Only leaves of the two terms enter the support test. The cut codes
chosen by the table need not themselves have local support.
-/
namespace Graviterra.GridMetric
open Filter RankForcing RankForcing.Table SignedSelection SignedOrbit
noncomputable section
variable {Λ : Type} {n m : ℕ} {S : Rules} (F : Λ → Flag (termRank S)) (t : Λ → ℝ)
local notation "T" => Term.universal S
local notation "D" => Table.seqTable (Term.universal S)
private def marked (i : Λ) := (D).code ((F i).cut (t i))

theorem local_codes (b : ℕ → Finset ℕ) (a : Term Λ n)
    (h : OnLeaves (fun i => Moving b ((F i).cut (t i))) a) :
    ∃ x : (T).Seq n, (D).representation.rel x = (D).representation.rel ((D).run (marked F t) a) ∧
      ∀ k, BlockProgram.onBlock Supported (b k) (x.val k) := by
  induction a with
  | zero k => exact ⟨(D).zero k,rfl,fun _ => trivial⟩
  | all k => exact ⟨(D).all k,rfl,fun _ => trivial⟩
  | gen i =>
    obtain ⟨x,hx,p⟩ := h
    exact ⟨x,(congrArg Subtype.val hx).trans ((D).code_spec _).symm,p⟩
  | meet _ _ l r =>
    obtain ⟨x,u,p⟩ := l h.1
    obtain ⟨y,v,q⟩ := r h.2
    refine ⟨(D).meet x y,?_,fun k => ⟨p k,q k⟩⟩
    rw [run,(D).representation.inf,(D).representation.inf,u,v]
  | join _ _ l r =>
    obtain ⟨x,u,p⟩ := l h.1
    obtain ⟨y,v,q⟩ := r h.2
    refine ⟨(D).join x y,?_,fun k => ⟨p k,q k⟩⟩
    rw [run,(D).representation.sup,(D).representation.sup,u,v]
  | push z _ e =>
    obtain ⟨x,u,p⟩ := e h
    refine ⟨(D).push z x,?_,p⟩
    rw [run,(D).representation.map,(D).representation.map,u]
  | pull z _ e =>
    obtain ⟨x,u,p⟩ := e h
    refine ⟨(D).pull z x,?_,p⟩
    rw [run,(D).representation.comap,(D).representation.comap,u]

theorem cut_product (h : Output S) (a : Term Λ m) (e : Term Λ n)
    {b c : ℕ → Finset ℕ} (d : ∀ k, Disjoint (b k) (c k))
    (l : OnLeaves (fun i => Moving b ((F i).cut (t i))) a)
    (r : OnLeaves (fun i => Moving c ((F i).cut (t i))) e) :
    (cutRules S F t).r (BlockProgram.matrix a e) =
      (cutRules S F t).r a * (cutRules S F t).r e := by
  obtain ⟨x,u,p⟩ := local_codes F t b a l
  obtain ⟨y,v,q⟩ := local_codes F t c e r
  have z := BlockProgram.independentLimits h.boxes x y (fun k => ⟨b k,c k,d k,p k,q k⟩)
  change (D).r ((D).run (marked F t) (BlockProgram.matrix a e)) =
    (D).r ((D).run (marked F t) a) * (D).r ((D).run (marked F t) e)
  rw [← (D).representation.rankEq _ _ u,← (D).representation.rankEq _ _ v]
  apply z.2
  rw [Seed.runBox,(D).relBox]
  exact congrArg₂ boxSpace u.symm v.symm

/-- The outer stage may change the flags and the two entire support
sequences. Exact matrix independence is retained in the passage table. -/
theorem limit_cut_product (h : Output S) (H : ℕ → Λ → Flag (termRank S))
    (u : ℕ → Λ → ℝ) (a : Term Λ m) (e : Term Λ n)
    (supports : ∀ᶠ k in atTop, ∃ b c : ℕ → Finset ℕ,
      (∀ i, Disjoint (b i) (c i)) ∧
      OnLeaves (fun i => Moving b ((H k i).cut (u k i))) a ∧
      OnLeaves (fun i => Moving c ((H k i).cut (u k i))) e) :
    let R := Passage.table (fun k => cutRules S (H k) (u k))
    R.r (BlockProgram.matrix a e) = R.r a * R.r e := by
  apply Passage.product
  apply tendsto_const_nhds.congr'
  filter_upwards [supports] with k hk
  obtain ⟨_,_,d,l,r⟩ := hk
  exact (sub_eq_zero.mpr (cut_product (H k) (u k) h a e d l r)).symm

#print axioms local_codes
#print axioms cut_product
#print axioms limit_cut_product
end
end Graviterra.GridMetric
