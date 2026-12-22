import TetraStereo.Gaussian.ProbabilityMaskAssembly
import TetraStereo.Gaussian.ProbabilityMaskCompare
import TetraStereo.Gaussian.ProbabilityMaskInvertible

/-!
# Graviterra — simultaneous transport under a change of proportions

One unit of the ring preserving all stable arithmetic predicates
intertwines the three-part actions for the entire given list.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {A B C F : Region}
  {K : Type} (X Y Z : K → AddMonoid.End (Space (gaussian I u hu)))
local notation "S" => gaussian I u hu
local notation "E" => ring I u hu
local notation "π₀" => proj I u hu
local notation "M" => fun i => mix A B (X i) (Y i) (Z i)
local notation "N" => fun i => mix C F (X i) (Y i) (Z i)

def common (T : AddMonoid.End (Space S)) : Prop :=
  (ambient S).alg.has (ScalarTerms.graph T) ∧ uniform T

theorem unit_transport
    (x : ∀ i, common (X i)) (y : ∀ i, common (Y i)) (z : ∀ i, common (Z i))
    (d : ∀ n, Disjoint (A n) (B n)) (e : ∀ n, Disjoint (C n) (F n))
    (l : Linked I u hu A C) (m : Linked I u hu B F) (r : Linked I u hu (rest A B) (rest C F)) :
    ∃ f ∈ E, ∃ g ∈ E, f*g = 1 ∧ g*f = 1 ∧ ∀ i,
      f * mix A B (X i) (Y i) (Z i) = mix C F (X i) (Y i) (Z i) * f := by
  have step (i) (P : Region) : π₀ P * mix A B (X i) (Y i) (Z i) =
      mix A B (X i) (Y i) (Z i) * π₀ P :=
    (diagonal (x i).2 (y i).2 (z i).2 A B P).eq.symm
  have a : Joins E M N (π₀ A) (π₀ C) :=
    Link.joins l X (fun i => (step i A).trans (restrict_left d _ _ _))
      (fun _ => restrict_left e _ _ _) (fun _ h i => commutes _ h (x i).1 (x i).2)
  have b : Joins E M N (π₀ B) (π₀ F) :=
    Link.joins m Y (fun i => (step i B).trans (restrict_middle d _ _ _))
      (fun _ => restrict_middle e _ _ _) (fun _ h i => commutes _ h (y i).1 (y i).2)
  have c : Joins E M N (π₀ (rest A B)) (π₀ (rest C F)) :=
    Link.joins r Z (fun i => (step i _).trans (restrict_right _ _ _ _ _))
      (fun _ => restrict_right _ _ _ _ _) (fun _ h i => commutes _ h (z i).1 (z i).2)
  have ab := a.sum b (distinct _ _ _ d) (distinct _ _ _ e)
  have abc := ab.sum c
    ((distinct _ _ _ (left_rest A B)).left (distinct _ _ _ (right_rest A B)))
    ((distinct _ _ _ (left_rest C F)).left (distinct _ _ _ (right_rest C F)))
  exact abc.global (total I u hu d) (total I u hu e)

#print axioms unit_transport

end Graviterra.ProbabilityMask
end
