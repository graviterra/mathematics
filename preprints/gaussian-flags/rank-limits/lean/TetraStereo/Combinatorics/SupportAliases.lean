import TetraStereo.Combinatorics.SupportPlacement

/-! # Support belongs to the limiting reading

If an equal reading has a local representative, the original reading
can be used in exactly the same matrix independence tests. The two
factors may choose different representatives for a shared letter.
-/
namespace Graviterra.Passage.Series
open RankForcing RankForcing.Table
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Series h ι) (owns : Finset ℕ → ι → Prop)
local notation "T" => Term.universal X.target

def representedOn (b : Finset ℕ) (i : ι) :=
  ∃ j, owns b j ∧ X.reading j = X.reading i

theorem represent_term {n : ℕ} {b : Finset ℕ} (a : Term (ι × ℚ) n)
    (ok : BlockProgram.onBlock (ownCut (X.representedOn owns)) b a) :
    ∃ e : Term (ι × ℚ) n, BlockProgram.onBlock (ownCut owns) b e ∧
      (T).representation.rel e = (T).representation.rel a := by
  induction a with
  | zero k => exact ⟨.zero k,trivial,rfl⟩
  | all k => exact ⟨.all k,trivial,rfl⟩
  | gen i =>
    obtain ⟨j,p,q⟩ := ok
    refine ⟨letter j i.2,p,?_⟩
    have z : interpret X.target (letter j i.2) = interpret X.target (.gen i) := by
      change _ = interpret X.target (letter i.1 i.2)
      rw [← X.rational,← X.rational,q]
    exact le_antisymm ((Term.realized_iff _ _ _).mpr ((interpretLe _ _ _).mp z.le))
      ((Term.realized_iff _ _ _).mpr ((interpretLe _ _ _).mp z.ge))
  | meet _ _ l r =>
    obtain ⟨x,u,p⟩ := l ok.1
    obtain ⟨y,v,q⟩ := r ok.2
    exact ⟨.meet x y,⟨u,v⟩,((T).representation.inf _ _).trans ((congrArg₂ (· ⊓ ·) p q).trans
      ((T).representation.inf _ _).symm)⟩
  | join _ _ l r =>
    obtain ⟨x,u,p⟩ := l ok.1
    obtain ⟨y,v,q⟩ := r ok.2
    exact ⟨.join x y,⟨u,v⟩,((T).representation.sup _ _).trans ((congrArg₂ (· ⊔ ·) p q).trans
      ((T).representation.sup _ _).symm)⟩
  | push t _ u =>
    obtain ⟨x,p,q⟩ := u ok
    exact ⟨.push t x,p,((T).representation.map _ _).trans ((congrArg (Submodule.map _) q).trans
      ((T).representation.map _ _).symm)⟩
  | pull t _ u =>
    obtain ⟨x,p,q⟩ := u ok
    exact ⟨.pull t x,p,((T).representation.comap _ _).trans ((congrArg (Submodule.comap _) q).trans
      ((T).representation.comap _ _).symm)⟩

theorem represented_independence
    (ind : BoxTerms.Independent (BlockProgram.products (ownCut owns)) X.target) :
    BoxTerms.Independent (BlockProgram.products (ownCut (X.representedOn owns))) X.target := by
  rintro ⟨m,a⟩ ⟨n,e⟩ _ ⟨⟨b,c,d,l,r⟩,rfl⟩
  obtain ⟨x,u,p⟩ := X.represent_term owns a l
  obtain ⟨y,v,q⟩ := X.represent_term owns e r
  change X.target.r (BlockProgram.matrix a e) = X.target.r a * X.target.r e
  have t : (T).representation.rel ((T).box x y) = (T).representation.rel ((T).box a e) := by
    rw [(T).relBox,(T).relBox,p,q]
  rw [BlockProgram.matrix_eq X.target]
  exact ((T).representation.rankEq _ _ t).symm.trans
    ((BlockProgram.factor ind d u v).trans (congrArg₂ (· * ·)
      ((T).representation.rankEq _ _ p) ((T).representation.rankEq _ _ q)))

#print axioms represent_term
#print axioms represented_independence
end
end Graviterra.Passage.Series
