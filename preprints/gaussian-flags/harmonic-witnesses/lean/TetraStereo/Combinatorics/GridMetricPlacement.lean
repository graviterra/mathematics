import TetraStereo.Combinatorics.GridMetricArity
import TetraStereo.Combinatorics.SeedTransport

/-! # Metric replication in arbitrary signed placements

The substitution for one letter is the cut of its normalized geometric
sum, for every positive arity. Each letter uses the prescribed placement,
including labels with negative sign. All term occurrences are replaced at
once, so the conclusion applies to arbitrary rational matrix diagrams.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory Set Replication RankForcing RankForcing.Table
  SignedOrbit SignedSelection CopyGrid ProbabilityTheory
open scoped NNReal
noncomputable section
variable {S : Rules} {ι : Type}

theorem basedIter {u : Finset ℕ} {F : ι → Flag (termRank S)} (l : List ι)
    (own : ∀ i ∈ l, Based u (F i)) : Based u (iter F l) := by
  induction l with
  | nil =>
    intro t
    change Block u (if t ≤ 0 then ⊤ else ⊥ : (Term.universal S).seqTable.family 1)
    split
    · exact blockFull
    · exact blockZero
  | cons i l ih =>
    exact (own i List.mem_cons_self).plus (ih (fun j hj => own j (List.mem_cons_of_mem _ hj)))

theorem normalOrigin : Normal (origin (realized S)) 0 := by
  intro t
  rw [gaussianReal_zero_var]
  change (termRank S).r (if t ≤ 0 then ⊤ else ⊥) = _
  by_cases e : t ≤ 0 <;> simp [e,(realized S).top,(realized S).bot,measureReal_def,Set.indicator]

variable (h : Output S)

theorem normalIter {b : ι → Finset ℕ} (u : ι → Label) (owns : ∀ i, Supported (b i) (u i))
    (l : List ι) (d : l.Pairwise fun i j => Disjoint (b i) (b j)) :
    Normal (iter (fun i => primitiveFlag h (u i)) l) l.length := by
  classical
  induction l with
  | nil => simpa only [iter,List.length_nil,Nat.cast_zero] using (normalOrigin (S := S))
  | cons i l ih =>
    obtain ⟨a,d⟩ := List.pairwise_cons.mp d
    let c := l.toFinset.biUnion b
    have dis : Disjoint (b i) c := by
      refine Finset.disjoint_left.mpr fun k hk e => ?_
      obtain ⟨j,hj,r⟩ := Finset.mem_biUnion.mp e
      exact Finset.disjoint_left.mp (a j (List.mem_toFinset.mp hj)) hk r
    have tail : Based c (iter (fun j => primitiveFlag h (u j)) l) := by
      apply basedIter
      intro j hj
      exact basedPrimitive h (supported_mono (fun _ e => Finset.mem_biUnion.mpr
        ⟨j,List.mem_toFinset.mpr hj,e⟩) (owns j))
    rw [iter,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
    exact normal_sum h dis (basedPrimitive h (owns i)) tail (normal_primitive h _) (ih d)

theorem normalizedAxes {b : ι → Finset ℕ} (u : ι → Label)
    (owns : ∀ i, Supported (b i) (u i)) (l : List ι)
    (pos : 0 < l.length) (d : l.Pairwise fun i j => Disjoint (b i) (b j)) (p : ℚ) :
    raw S (l.map fun i => axis (u i)) p =
      (mean (fun i => primitiveFlag h (u i)) l).cut p := by
  haveI : NoAtoms (gaussianReal 0 (l.length:ℝ≥0)) :=
    noAtoms_gaussianReal (by positivity)
  exact rawExact (fun i t => primitiveCut h (u i) t) h.boxes
    (fun i t => supported_axis (owns i) t) pos d p (normalIter h u owns l d) (measure_singleton _)

def replicaFlag (P : Placement) (l : Label) :=
  mean (fun i => primitiveFlag h (rename (P.send ⟨P.block l,i⟩) l))
    (List.ofFn (id : Fin (P.copies (P.block l)) → _))

theorem replicaCut (P : Placement) (l : Label)
    (own : Supported (P.source (P.block l)) l) (p : ℚ) :
    (Term.universal S).seqTable.realize (normalized S (P.plan.rows l) p) =
      (replicaFlag h P l).cut p := by
  let q := P.copies (P.block l)
  let b (i : Fin q) := P.target ⟨P.block l,i⟩
  let u (i : Fin q) := rename (P.send ⟨P.block l,i⟩) l
  let L := List.ofFn (id : Fin q → Fin q)
  have len : L.length = q := List.length_ofFn
  have owns (i : Fin q) : Supported (b i) (u i) :=
    Seed.sendSupport (P.input ⟨P.block l,i⟩) (P.rest _) own
  have nd : L.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have pw : L.Pairwise fun i j => Disjoint (b i) (b j) :=
    List.Pairwise.imp (fun ne => P.fresh (fun e => ne (by simpa using e))) nd
  have e := normalizedAxes h u owns L (len.symm ▸ P.positive _) pw p
  unfold L at e
  rw [List.map_ofFn,Function.comp_id] at e
  exact e

#print axioms normalIter
#print axioms normalizedAxes
#print axioms replicaCut

variable {n : ℕ}

def chartTest (F : Label → Flag (termRank S)) : Term.Test Label where
  V := (Term.universal S).seqTable.Space
  mark l := ((F l).cut l.threshold).val

theorem realization (P : Placement) (a : Term Label n) (ok : P.applies a) :
    (Term.universal S).seqTable.representation.rel (substitute P.plan S a) =
      Term.eval (chartTest (replicaFlag h P)) a := by
  unfold substitute
  induction a with
  | zero k => exact (Term.universal S).seqTable.representation.bot k
  | all k => exact (Term.universal S).seqTable.representation.top k
  | gen l => exact congrArg Subtype.val (replicaCut h P l ok l.threshold)
  | meet x y hx hy =>
    rw [run,(Term.universal S).seqTable.representation.inf,hx ok.1,hy ok.2,Term.eval]
  | join x y hx hy =>
    rw [run,(Term.universal S).seqTable.representation.sup,hx ok.1,hy ok.2,Term.eval]
  | push t x hx =>
    rw [run,(Term.universal S).seqTable.representation.map,hx ok,Term.eval]
    rfl
  | pull t x hx =>
    rw [run,(Term.universal S).seqTable.representation.comap,hx ok,Term.eval]
    rfl

theorem primitiveRealization (a : Term Label n) :
    (interpret S a).val = Term.eval (chartTest (primitiveFlag h)) a := by
  induction a with
  | zero k => exact (Term.universal S).seqTable.representation.bot k
  | all k => exact (Term.universal S).seqTable.representation.top k
  | gen l => exact congrArg Subtype.val (primitiveCut h l l.threshold).symm
  | meet x y hx hy =>
    exact ((Term.universal S).seqTable.representation.inf
        ((Term.universal S).const x) ((Term.universal S).const y)).trans (congrArg₂ (· ⊓ ·) hx hy)
  | join x y hx hy =>
    exact ((Term.universal S).seqTable.representation.sup
        ((Term.universal S).const x) ((Term.universal S).const y)).trans (congrArg₂ (· ⊔ ·) hx hy)
  | push t x hx =>
    exact ((Term.universal S).seqTable.representation.map t
      ((Term.universal S).const x)).trans (congrArg (Submodule.map (RationalPoints.mat (Term.universal S).seqTable.Space t)) hx)
  | pull t x hx =>
    exact ((Term.universal S).seqTable.representation.comap t
      ((Term.universal S).const x)).trans (congrArg (Submodule.comap (RationalPoints.mat (Term.universal S).seqTable.Space t)) hx)

/-- Simultaneous replication for every finite rational diagram.
The original and copy rows are interpreted in the very same space. -/
theorem metricReplication (P : Placement) (a : Term Label n) (ok : P.applies a) :
    ∃ U V : (Term.universal S).seqTable.family n,
      U.val = Term.eval (chartTest (primitiveFlag h)) a ∧
      V.val = Term.eval (chartTest (replicaFlag h P)) a ∧
      (Term.universal S).seqTable.size U = S.r a ∧
      (Term.universal S).seqTable.size V = S.r a := by
  refine ⟨interpret S a,(Term.universal S).seqTable.realize (substitute P.plan S a),
    primitiveRealization h a,realization h P a ok,rankInterpret S a,?_⟩
  rw [(Term.universal S).seqTable.realize_size,h.replicate P a ok]

#print axioms primitiveRealization
#print axioms metricReplication

end
end Graviterra.GridMetric
