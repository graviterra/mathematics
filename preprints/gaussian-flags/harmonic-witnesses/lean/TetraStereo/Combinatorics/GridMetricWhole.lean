import TetraStereo.Combinatorics.GridMetricRegroup

/-! An expression is formed inside one source block. Copying it as
one geometric reading agrees with copying each of its primitive inputs.
Different expressions in the final test may use different blocks. -/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedOrbit SignedSelection
noncomputable section
variable {S : Rules} {P : Placement} {k : Fin P.count} {h : Output S}
  {A : Flag (termRank S)}
local notation "G" => realized S

namespace Whole

theorem zero (h : Output S) (P : Placement) (k : Fin P.count) : Whole h P k (origin (G)) := by
  have eq (i) : sendFlag h P k (origin (G)) i = origin (G) :=
    (rigid (R := S) ⟨rename (P.send ⟨k,i⟩),h.action _⟩).zero
  refine ⟨?_,fun i => (congrArg average (eq i)).trans (center_origin S),?_⟩
  · intro i
    rw [eq]
    intro t
    change Block _ (if t ≤ 0 then ⊤ else ⊥ : (Term.universal S).seqTable.family 1)
    split
    · exact blockFull
    · exact blockZero
  have a := scale_mean 0 (sendFlag h P k (origin (G))) (List.ofFn id)
  simp only [scale_nonpos _ le_rfl] at a
  rw [wholeMean,show sendFlag h P k (origin (G)) = fun _ => origin (G) from funext eq,← a]
  exact Copies.zero

theorem scaled (hA : Whole h P k A) {r : ℝ} (hr : 0 ≤ r) : Whole h P k (scale (G) r A) := by
  have e (i) : sendFlag h P k (scale (G) r A) i = scale (G) r (sendFlag h P k A i) :=
    (rigid (R := S) ⟨rename (P.send ⟨k,i⟩),h.action _⟩).scale r hr A
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · rw [e]
    exact (hA.based i).scale r
  · rw [e]
    exact center_scale (hA.center i) r
  · rw [wholeMean,show sendFlag h P k (scale (G) r A) =
        fun i => scale (G) r (sendFlag h P k A i) from funext e,← scale_mean]
    exact hA.paired.scale _

theorem basic (h : Output S) {l : Label} (u : Supported (P.source (P.block l)) l) :
    Whole h P (P.block l) (primitiveFlag h l) := by
  have e (i) : sendFlag h P (P.block l) (primitiveFlag h l) i =
      primitiveFlag h (rename (P.send ⟨P.block l,i⟩) l) := primitiveAct h _ _
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · rw [e]
    exact basedPrimitive h (Seed.sendSupport (P.input _) (P.rest _) u)
  · rw [e]
    exact center_primitive h _
  · rw [wholeMean,show sendFlag h P (P.block l) (primitiveFlag h l) =
        fun i => primitiveFlag h (rename (P.send ⟨P.block l,i⟩) l) from funext e]
    exact Copies.primitive h l u

end Whole

inductive Form (h : Output S) (P : Placement) (k : Fin P.count) : Flag (termRank S) → Prop
  | zero : Form h P k (origin (G))
  | basic {l : Label} : P.block l = k → Supported (P.source k) l → Form h P k (primitiveFlag h l)
  | scaled {A c} : Form h P k A → 0 ≤ c → Form h P k (scale (G) c A)
  | add {A B} : Form h P k A → Form h P k B → Form h P k (plus (G) A B)

theorem Form.whole (a : Form h P k A) : Whole h P k A := by
  induction a with
  | zero => exact Whole.zero _ _ _
  | basic e u => subst k; exact Whole.basic h u
  | scaled _ c u => exact u.scaled c
  | add _ _ u v => exact u.add v

/-- Simultaneous replication of *whole* expressions. Expressions sharing
a block may overlap. Each copy uses the same action on that block. -/
theorem wholeReplication {ι : Type} {n : ℕ} (h : Output S) (P : Placement)
    (b : ι → Fin P.count) (X : ι → Flag (termRank S))
    (ok : ∀ i, Form h P (b i) (X i)) (t : ι → ℝ) (a : Term ι n) :
    ∃ U V : (Term.universal S).seqTable.family n,
      U.val = Term.eval (testAt X t) a ∧
      V.val = Term.eval (testAt (fun i => wholeMean h P (b i) (X i)) t) a ∧
      (Term.universal S).seqTable.size U = (Term.universal S).seqTable.size V :=
  realReplication h (fun i => (ok i).whole.paired) t a

#print axioms wholeReplication
#print axioms Whole.zero
#print axioms Whole.basic
#print axioms Form.whole
end
end Graviterra.GridMetric
