import TetraStereo.Combinatorics.GridMetricClosure

/-! # Metric diagrams at arbitrary real thresholds

A single placement preserves every joint rank test on both primitive
readings and their metric expressions. In particular the claim covers
two different expressions on overlapping supports. Only the replicated
blocks need be mutually disjoint.
-/
namespace Graviterra.GridMetric
open MeasureTheory RankForcing RankForcing.Table SignedOrbit SignedSelection CopyGrid Replication
noncomputable section
variable {S : Rules} {P : Placement}
  {A B X Y : Flag (termRank S)}

def Copies (P : Placement) (A B : Flag (termRank S)) :=
  ∀ t : ℝ, Follows P (A.cut t) (B.cut t)

namespace Copies

theorem rational (a : ∀ p : ℚ, Follows P (A.cut p) (B.cut p)) : Copies P A B := by
  have eq (Z : Flag (termRank S)) (t : ℝ) :
      Z.cut t = ⨅ p : {p : ℚ // (p:ℝ) < t}, Z.cut p.val := by
    refine le_antisymm (le_iInf fun p => Z.anti p.property.le) ?_
    conv_rhs => rw [← congrFun (closedCuts (realized S) Z measurable_fst
      (xmass (realized S) Z Z)) t]
    apply le_sInf
    rintro _ ⟨p,hp,rfl⟩
    exact iInf_le (fun p : {p : ℚ // (p:ℝ) < t} => Z.cut p.val) ⟨p,hp⟩
  intro t
  rw [eq A t,eq B t]
  exact Follows.meets (fun p => a p.val)

lemma rows (P : Placement) (l : Label) (p : ℚ) :
    P.plan.rows (relevel l p) = P.plan.rows l := by
  let r (i : Fin P.count) := List.ofFn (fun j : Fin (P.copies i) => fun t : ℚ =>
    (Term.gen (rename (P.send ⟨i,j⟩) (relevel l t))))
  exact congrArg r (P.common (relevel l p) l rfl rfl)

theorem primitive (h : Output S) (l : Label)
    (own : Supported (P.source (P.block l)) l) :
    Copies P (primitiveFlag h l) (replicaFlag h P l) := by
  apply rational
  intro p
  have ok : P.applies (.gen (relevel l p)) := by
    change Supported (P.source (P.block (relevel l p))) (relevel l p)
    rw [P.common (relevel l p) l rfl rfl]
    exact supported_axis own p
  rw [primitiveCut h,← replicaCut h P l own p,← rows P l p]
  exact Follows.term S _ ok

theorem zero : Copies P (origin (realized S)) (origin (realized S)) := by
  intro t
  change Follows P (if t ≤ 0 then ⊤ else ⊥ :
    (Term.universal S).seqTable.family 1) (if t ≤ 0 then ⊤ else ⊥)
  split
  · exact Follows.top
  · exact Follows.bot

theorem scale (a : Copies P A B) (c : ℝ) :
    Copies P (GridMetric.scale (realized S) c A) (GridMetric.scale (realized S) c B) := by
  by_cases e : 0 < c
  · intro t
    rw [scaledCut _ _ e,scaledCut _ _ e]
    exact a _
  rw [GridMetric.scale,GridMetric.scale,dif_neg e,dif_neg e]
  exact zero

theorem plus (a : Copies P A B) (b : Copies P X Y) :
    Copies P (GridMetric.plus (realized S) A X) (GridMetric.plus (realized S) B Y) := by
  intro t
  change Follows P (sumCut A.cut X.cut t) (sumCut B.cut Y.cut t)
  apply Follows.meets
  intro n
  apply Follows.joins
  intro p
  apply Follows.joins
  intro q
  by_cases e : t-width n ≤ (p:ℝ)+q
  · simp only [iSup_pos e]
    exact (a p).inf (b q)
  simp only [iSup_neg e]
  exact Follows.bot

#print axioms primitive
#print axioms plus

variable {ι : Type}

theorem iter {F G : ι → Flag (termRank S)} (a : ∀ i, Copies P (F i) (G i))
    (l : List ι) : Copies P (GridMetric.iter F l) (GridMetric.iter G l) := by
  induction l with
  | nil => exact zero
  | cons i _ ih => exact (a i).plus ih

theorem mean {F G : ι → Flag (termRank S)} (a : ∀ i, Copies P (F i) (G i))
    (l : List ι) : Copies P (GridMetric.mean F l) (GridMetric.mean G l) :=
  (iter a l).scale _

theorem pairLaw (h : Output S) (a : Copies P A B) (b : Copies P X Y) :
    law (realized S) A X = law (realized S) B Y := by
  apply law_unique
  intro p q
  exact (Follows.sameSize h ((a p).inf (b q))).trans (joint (realized S) B Y p q)

theorem distance (h : Output S) (a : Copies P A B) (b : Copies P X Y) :
    sq (realized S) A X = sq (realized S) B Y := by
  rw [sq,sq,pairLaw h a b]

#print axioms pairLaw
#print axioms distance
end Copies

variable {ι : Type} {n : ℕ}

def testAt (F : ι → Flag (termRank S)) (t : ι → ℝ) : Term.Test ι where
  V := (Term.universal S).seqTable.Space
  mark i := ((F i).cut (t i)).val

theorem pairedTerm {F G : ι → Flag (termRank S)}
    (c : ∀ i, Copies P (F i) (G i)) (t : ι → ℝ) (a : Term ι n) :
    ∃ U V : (Term.universal S).seqTable.family n,
      U.val = Term.eval (testAt F t) a ∧ V.val = Term.eval (testAt G t) a ∧ Follows P U V := by
  induction a with
  | all k => exact ⟨⊤,⊤,rfl,rfl,Follows.top⟩
  | zero k => exact ⟨⊥,⊥,rfl,rfl,Follows.bot⟩
  | gen i => exact ⟨(F i).cut (t i),(G i).cut (t i),rfl,rfl,c i _⟩
  | meet x y hx hy =>
    obtain ⟨U,V,u,v,p⟩ := hx
    obtain ⟨W,Z,w,z,q⟩ := hy
    exact ⟨U ⊓ W,V ⊓ Z,congrArg₂ (· ⊓ ·) u w,congrArg₂ (· ⊓ ·) v z,p.inf q⟩
  | join x y hx hy =>
    obtain ⟨U,V,u,v,p⟩ := hx
    obtain ⟨W,Z,w,z,q⟩ := hy
    exact ⟨U ⊔ W,V ⊔ Z,congrArg₂ (· ⊔ ·) u w,congrArg₂ (· ⊔ ·) v z,p.sup q⟩
  | push f x hx =>
    obtain ⟨U,V,u,v,p⟩ := hx
    refine ⟨RankAction.image f U,RankAction.image f V,?_,?_,p.push f⟩
    · rw [RankAction.image_val,u,Term.eval]; rfl
    rw [RankAction.image_val,v,Term.eval]; rfl
  | pull f x hx =>
    obtain ⟨U,V,u,v,p⟩ := hx
    refine ⟨RankAction.preimage f U,RankAction.preimage f V,?_,?_,p.pull f⟩
    · rw [RankAction.preimage_val,u,Term.eval]; rfl
    rw [RankAction.preimage_val,v,Term.eval]; rfl

/-- Joint rank equality after arbitrary real cuts on matched metric
expressions followed by any finite rational matrix diagram. -/
theorem realReplication (h : Output S) {F G : ι → Flag (termRank S)}
    (c : ∀ i, Copies P (F i) (G i)) (t : ι → ℝ) (a : Term ι n) :
    ∃ U V : (Term.universal S).seqTable.family n,
      U.val = Term.eval (testAt F t) a ∧ V.val = Term.eval (testAt G t) a ∧
      (Term.universal S).seqTable.size U = (Term.universal S).seqTable.size V := by
  obtain ⟨U,V,u,v,p⟩ := pairedTerm c t a
  exact ⟨U,V,u,v,p.sameSize h⟩

#print axioms realReplication

/-- An actual arbitrary signed weighted chart and its simultaneous
replacement. Signs come from the labels. The weights supply magnitudes. -/
theorem weightedCopies (h : Output S) (P : Placement) (l : ι → Label)
    (own : ∀ i, Supported (P.source (P.block (l i))) (l i)) (w : ι → ℝ) (order : List ι) :
    Copies P (iter (fun i => scale (realized S) |w i| (primitiveFlag h (l i))) order)
      (iter (fun i => scale (realized S) |w i| (replicaFlag h P (l i))) order) :=
  Copies.iter (fun i => (Copies.primitive h (l i) (own i)).scale |w i|) order

#print axioms weightedCopies

end
end Graviterra.GridMetric
