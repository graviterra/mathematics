import TetraStereo.Gaussian.ProbabilityPlaneRows
import TetraStereo.Gaussian.ProbabilityPlaneSize
import TetraStereo.Gaussian.ProbabilityMaskInvertible

/-!
# Graviterra — the paired rows in the arithmetic preserver ring

This part needs only arithmeticity, preservation of the old diagram by
the prefix selectors and U, and commutation of those selectors with U.
-/

noncomputable section
namespace Graviterra.ProbabilityPlane
open Set Function Hat Shear Filter ScalarTable ScalarTerms ProbabilityMask
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {D : Old (Space (gaussian I u hu))}
  {U : AddMonoid.End (Space (gaussian I u hu))}
local notation "S" => gaussian I u hu
local notation "op" => MatrixSlots.operation I u hu
local notation "π₀" => proj I u hu

structure Hypotheses (D : Old (Space S)) (U : AddMonoid.End (Space S)) : Prop where
  inside : InAmbient (ambient S) D
  prefix_preserves : ∀ f, Preserves D (op f)
  named : (ambient S).alg.has (ScalarTerms.graph U)
  keeps : Preserves D U
  common : uniform U

namespace Hypotheses
variable (h : Hypotheses D U) {s t : ℝ} {A B : Region}

def RingOf (h : Hypotheses D U) := Algebra h.inside U

instance : Ring h.RingOf := inferInstanceAs (Ring (Algebra h.inside U))

def selectRows (f : MatrixSlots.Family) : h.RingOf :=
  ⟨op f,ProbabilityMask.graph _ _ _ f,h.prefix_preserves f,(h.common f).symm.eq⟩

def generator : h.RingOf := ⟨U,h.named,h.keeps,rfl⟩

def piece (A : Region) : h.RingOf := h.selectRows (fun n => MatrixSlots.select (A n))

def partAt (i : Bool) (t : ℝ) : h.RingOf := h.piece (side i t)

def both (t : ℝ) : h.RingOf := h.partAt false t + h.partAt true t

def flip : h.RingOf := h.selectRows (fun n p => some (reflect n p))

theorem central (X : h.RingOf) : Commute X h.generator := Subtype.ext X.property.2.2

theorem commute (A B : Region) : Commute (h.piece A) (h.piece B) :=
  Subtype.ext (projections (I := I) (u := u) (hu := hu) A B).eq

theorem under (a : ∀ n, A n ⊆ B n) : h.piece A*h.piece B = h.piece A :=
  Subtype.ext (ProbabilityMask.inside _ _ _ a)

theorem above (a : ∀ n, A n ⊆ B n) : h.piece B*h.piece A = h.piece A :=
  Subtype.ext (over _ _ _ a)

theorem separate (a : ∀ n, Disjoint (A n) (B n)) : h.piece A*h.piece B = 0 :=
  Subtype.ext (outside _ _ _ a)

theorem union (a : ∀ n, Disjoint (A n) (B n)) :
    h.piece (fun n => A n ∪ B n) = h.piece A + h.piece B :=
  Subtype.ext (ProbabilityMask.plus _ _ _ a)

theorem whole : h.piece (fun _ => Finset.univ) = 1 := Subtype.ext (top _ _ _)

theorem pair : h.both 1 = 1 := by
  unfold both partAt
  rw [← h.union (opposite (by decide : false ≠ true) _ _),funext cover,h.whole]

theorem involution : h.flip*h.flip = 1 := by
  apply Subtype.ext
  change op (fun n p => some (reflect n p)) * op (fun n p => some (reflect n p)) = 1
  rw [MatrixSlots.operation_mul,← MatrixSlots.operation_one I u hu]
  congr 1
  funext n p
  simp [reflect_reflect]

theorem swap (i : Bool) (t : ℝ) :
    h.flip * h.partAt i t = h.partAt (!i) t * h.flip := by
  apply Subtype.ext
  change op (fun n p => some (reflect n p)) * π₀ (side i t) =
    π₀ (side (!i) t) * op (fun n p => some (reflect n p))
  rw [proj,proj,MatrixSlots.operation_mul,MatrixSlots.operation_mul]
  congr 1
  funext n p
  by_cases a : p ∈ side (!i) t n <;> simp [MatrixSlots.select,reflect_mem,a]

#print axioms selectRows
#print axioms central
#print axioms commute
#print axioms under
#print axioms above
#print axioms separate
#print axioms union
#print axioms whole
#print axioms pair
#print axioms involution
#print axioms swap

end Hypotheses
end Graviterra.ProbabilityPlane
end
