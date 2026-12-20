import TetraStereo.Combinatorics.SeedBudget

/-! A cut on a disjoint block factors through every join of a finite
grid. No law of distributivity is asserted on the ambient lattice. -/
namespace Graviterra.Seed
open RankForcing RankForcing.Table SignedOrbit SignedSelection BoxTerms CopyGrid
noncomputable section
variable {R : Rules} {s t : Finset ℕ} {a b c : Term Label 1}
local notation "J" => interpret R
local notation "K" => termRank R

abbrev Here (s : Finset ℕ) (a : Term Label 1) := BlockProgram.onBlock Supported s a

theorem prod (ind : Independent disjointBoxes R) (d : Disjoint s t)
    (ha : Here s a) (hb : Here t b) :
    (K).r (J a ⊓ J b) = (K).r (J a) * (K).r (J b) := by
  rw [asInf,termSize,termSize,termSize,← scalarBox R]
  exact BlockProgram.factor ind d ha hb

theorem splitJoin (ind : Independent disjointBoxes R) (d : Disjoint s t)
    (ha : Here s a) (hb : Here t b) (hc : Here t c) :
    J a ⊓ (J b ⊔ J c) = (J a ⊓ J b) ⊔ (J a ⊓ J c) := by
  have le := sup_le (inf_le_inf_left (J a) (le_sup_left : J b ≤ J b ⊔ J c))
    (inf_le_inf_left _ le_sup_right)
  have st : StrictMono (K).r := (Term.universal R).seqTable.sizeStrict
  refine (le_antisymm le ?_).symm
  by_contra h
  have w := st (lt_of_le_not_ge le h)
  have p := prod ind d ha (show Here t (.join b c) from ⟨hb,hc⟩)
  have q := prod ind d ha (show Here t (.meet b c) from ⟨hb,hc⟩)
  rw [← asSup] at p
  rw [← asInf] at q
  have k := (K).add (J a ⊓ J b) (J a ⊓ J c)
  rw [show (J a ⊓ J b) ⊓ (J a ⊓ J c) = J a ⊓ (J b ⊓ J c) from by ac_rfl,
    prod ind d ha hb,prod ind d ha hc,q] at k
  linarith only [w,k,p,congrArg (fun z => (K).r (J a)*z) ((K).add (J b) (J c))]

lemma bottom (R : Rules) : interpret R (.zero 1) = ⊥ :=
  Subtype.ext ((Term.universal R).seqTable.representation.bot 1)

lemma full (R : Rules) : interpret R (.all 1) = ⊤ :=
  Subtype.ext ((Term.universal R).seqTable.representation.top 1)

theorem through (ind : Independent disjointBoxes R) (d : Disjoint s t)
    (ha : Here s a) (f g : ℤ → Term Label 1) (ks : List ℤ)
    (h : ∀ k, Here t (g k) ∧ J (f k) = J a ⊓ J (g k)) :
    Here t (meshJoin g ks) ∧ J (meshJoin f ks) = J a ⊓ J (meshJoin g ks) := by
  induction ks with
  | nil => exact ⟨trivial,by simp [meshJoin,bottom]⟩
  | cons i is ih =>
    refine ⟨⟨(h i).1,ih.1⟩,?_⟩
    rw [meshJoin,meshJoin,← asSup,← asSup,(h i).2,ih.2,splitJoin ind d ha (h i).1 ih.1]

theorem splitWalk (ind : Independent disjointBoxes R) (d : Disjoint s t)
    (ha : Here s a) (m : ℕ) (g : ℚ → Bool) (l : List (Axis Label))
    (hl : ∀ y ∈ l, ∀ p, Here t (y p)) (v : ℚ)
    (hb : Here t b) (hc : J c = J a ⊓ J b) :
    Here t (walk m g l v b) ∧ J (walk m g l v c) = J a ⊓ J (walk m g l v b) := by
  induction l generalizing v b c with
  | nil =>
    rw [walk,walk]
    split
    · exact ⟨hb,hc⟩
    · exact ⟨trivial,by simp [bottom]⟩
  | cons y ys ih =>
    rw [walk,walk]
    apply through ind d ha
    intro k
    apply ih (fun z h => hl z (List.mem_cons_of_mem _ h))
    · exact ⟨hb,hl y List.mem_cons_self _⟩
    · rw [← asInf,← asInf,hc,inf_assoc]

#print axioms splitJoin
#print axioms splitWalk
end
end Graviterra.Seed
