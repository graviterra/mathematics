import TetraStereo.Gaussian.ProbabilityMaskMetric
import TetraStereo.Gaussian.ProbabilityMaskRank
import TetraStereo.Gaussian.MatrixSlotsRing

/-!
# Graviterra — rank inequalities in the ring of arithmetic operators
-/

noncomputable section
namespace Graviterra.ProbabilityPlane
open Set Function Hat ScalarTable ScalarTerms ProbabilityMask
variable {S : Hat.System} {D : Old (Space S)} {U : AddMonoid.End (Space S)}

abbrev Algebra (hd : InAmbient (ambient S) D) (U : AddMonoid.End (Space S)) :=
  ↥(MatrixSlots.admissible hd U)

variable {hd : InAmbient (ambient S) D}

def size (X : Algebra hd U) := rank (cut X.val (univ : Set (Unit → Space S)))

theorem size_sub (X Y : Algebra hd U) : size (X-Y) = distance X.val Y.val := by
  have h := price X.property.1 Y.property.1 Unit
  rw [Fintype.card_unit,Nat.cast_one,one_mul] at h
  exact h

theorem size_swap (X Y : Algebra hd U) : size (X-Y) = size (Y-X) := by
  rw [size_sub,size_sub,symmetric_distance X.property.1 Y.property.1]

theorem size_prod (A X B : Algebra hd U) : size (A*X*B) ≤ size X := by
  apply ProbabilityMask.compare (X := (A*X*B).val) (Y := X.val) (A := A.val) (B := B.val)
    (ambient S).alg.full (A*X*B).property.1 X.property.1 A.property.1
  · exact fun _ _ => mem_univ _
  rfl

theorem size_add (X Y : Algebra hd U) : size (X+Y) ≤ size X + size Y := by
  let P : Set (Unit → Space S) := univ
  have hx := named (P := P) (ambient S).alg.full X.property.1
  have hy := named (P := P) (ambient S).alg.full Y.property.1
  apply le_trans (mono (ranks S) (named (P := P) (ambient S).alg.full (X+Y).property.1)
    (plus_has (ranks S) hx hy) ?_)
  · apply (le_add_of_nonneg_right
      (nonneg (ranks S) ((ambient S).alg.cap hx hy))).trans_eq
    exact modular (ranks S) hx hy
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨_,⟨v,hv,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩

#print axioms size_sub
#print axioms size_swap
#print axioms size_prod
#print axioms size_add

end Graviterra.ProbabilityPlane
end
