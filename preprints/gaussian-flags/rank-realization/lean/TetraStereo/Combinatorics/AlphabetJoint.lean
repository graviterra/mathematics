import TetraStereo.Combinatorics.AlphabetProduct

/-! Simultaneous doubling of mixed-alphabet words. The matching is a
product of separate bijections. Independence on disjoint inputs remains
exact, even when the exceptional inputs are included. -/
namespace Graviterra.Alphabet
open Fintype Real
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each selected input contributes one copy of the unique label. -/
private def selected {A : Type} (S : Finset A) : Rectangle A Unit where
  copies := S.card
  place := ⟨fun z => S.equivFin.symm z.2, fun _ _ h =>
    Prod.ext (Subsingleton.elim _ _) (S.equivFin.symm.injective (Subtype.ext h))⟩
  read _ := ()
  decode _ := rfl

theorem lossJoint {A : ι → Type} [∀ i, Fintype (A i)] (S : ∀ i, Finset (A i))
    (T K : ℕ) (h : ∀ i, (card (A i) - (S i).card) * T ≤ K * card (A i)) :
    (card (∀ i, A i) - (piFinset S).card) * T ≤ K * card ι * card (∀ i, A i) := by
  have p := Rectangle.boundTogether (fun i => selected (S i)) T K (fun i => by
    simpa only [Rectangle.loss,selected,card_unit,one_mul] using h i)
  simpa only [Rectangle.loss,Rectangle.together,selected,card_piFinset,
    card_pi,card_fin,card_unit,Finset.prod_const_one,one_mul] using p

omit [DecidableEq ι] in
/-- The total number of fresh bits on all the long blocks. -/
theorem jointPadding {D : ι → ℕ} (pos : ∀ i, 0 < D i) (n : ℕ) :
    (∑ i, (padding (D i) n : ℝ)) ≤ card ι * (√(n:ℝ) + 4) := by
  simpa [mul_add] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (paddingBound (pos i) n).le)

/-- Match all coordinates at once with one bijection per coordinate.
A single exceptional set covers every reading of this entire diagram. -/
theorem jointDoubling {D : ι → ℕ} (pos : ∀ i, 0 < D i) (n : ℕ) :
    ∃ e : ∀ i, Long (D i) n ≃ Source (D i) n × Source (D i) n,
    ∃ G : Finset (∀ i, Long (D i) n),
      (card (∀ i, Long (D i) n) - G.card) * 2 ^ slack n ≤
        2 * card ι * card (∀ i, Long (D i) n) ∧
      ∀ a ∈ G, ∀ i,
        ((code (pos i) n).read ((Equiv.piCongrRight e a) i).1,
         (code (pos i) n).read ((Equiv.piCongrRight e a) i).2) =
        splitWord (D i) n ((code (pos i) (n+n)).read (a i).1) := by
  choose e S h m using fun i => doubling (pos i) n
  exact ⟨e,piFinset S,lossJoint S _ _ h,fun a ha i => m i (a i) (mem_piFinset.mp ha i)⟩

/-- All local tests on separately encoded inputs have exactly the product
probability under uniform sampling, with no deletion of exceptional inputs.
Both the favorable counts and the normalizers factor exactly. -/
theorem exactBoxes {A W : ι → Type} [∀ i, Fintype (A i)]
    (read : ∀ i, A i → W i) (P : ∀ i, W i → Prop) [∀ i, DecidablePred (P i)] :
    ((Finset.univ.filter (fun a : ∀ i, A i => ∀ i, P i (read i (a i)))).card : ℝ) /
      card (∀ i, A i) =
    ∏ i, ((Finset.univ.filter (fun a : A i => P i (read i a))).card : ℝ) / card (A i) := by
  have e : Finset.univ.filter (fun a : ∀ i, A i => ∀ i, P i (read i (a i))) =
      piFinset (fun i => Finset.univ.filter (fun a : A i => P i (read i a))) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_piFinset]
  rw [e,card_piFinset,card_pi,Nat.cast_prod,Nat.cast_prod,Finset.prod_div_distrib]

#print axioms lossJoint
#print axioms jointPadding
#print axioms jointDoubling
#print axioms exactBoxes
end
end Graviterra.Alphabet
