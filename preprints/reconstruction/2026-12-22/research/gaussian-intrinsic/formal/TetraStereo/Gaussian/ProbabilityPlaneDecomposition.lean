import TetraStereo.Gaussian.ProbabilityPlaneRestriction
import TetraStereo.Gaussian.ProbabilityMaskKernel

/-!
# Graviterra — six-way rank decomposition of every experiment kernel

Projection invariance is enough for additivity. Full prefix invariance
will be used only on the four common operators after restriction.
-/

noncomputable section
namespace Graviterra.ProbabilityPlane
open Set Function Hat Shear Filter ScalarTable ScalarTerms ProbabilityMask ScalarChain
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {D : Old (Space (gaussian I u hu))}
  {U : AddMonoid.End (Space (gaussian I u hu))}
local notation "S" => gaussian I u hu
local notation "op" => MatrixSlots.operation I u hu
local notation "π₀" => proj I u hu

variable {J K : Type} [Fintype J] [Fintype K]
  {P : Set (J → Space (gaussian I u hu))}

def portions (P : Set (J → Space S)) (i : Bool) (s t : ℝ) :=
  content P (interval i 0 s) + content P (interval i s t) + content P (interval i t 1)

variable (hp : (ambient (gaussian I u hu)).alg.has P)
  (d : ∀ A, ∀ v ∈ P, proj I u hu A ∘ v ∈ P)

include hp d in
theorem additive {A B : Region} (a : ∀ n, Disjoint (A n) (B n)) :
    content P (fun n => A n ∪ B n) = content P A + content P B :=
  ProbabilityMask.sum hp (has _ _ _ A) (has _ _ _ _) (d B) (ProbabilityMask.plus _ _ _ a)
    (ProbabilityMask.inside _ _ _ (fun _ => Finset.subset_union_left))
    (over _ _ _ (fun _ => Finset.subset_union_right)) (outside _ _ _ a)

include hp d in
theorem whole_side (i : Bool) {s t : ℝ} (e : s ≤ t) (f : t ≤ 1) :
    portions P i s t = content P (side i 1) := by
  rw [portions,from_zero,← additive hp d (ProbabilityPlane.disjoint i s t),extend i e,
    ← additive hp d (ProbabilityPlane.disjoint i t 1),extend i f]

include hp d in
theorem six (x : Point) :
    rank P = portions P false x.left x.total + portions P true x.right x.total := by
  rw [whole_side hp d _ x.left_le x.total_le,whole_side hp d _ x.right_le x.total_le,
    ← additive hp d (opposite (by decide : false ≠ true) 1 1),funext cover,content,top,unit]

variable (i o : K → J) (g : stable I u hu P)
  {X Y : AddMonoid.End (Space (gaussian I u hu))}
include hp g in
theorem test_piece {s t : ℝ} {j : Bool} (a : 0 ≤ s) (b : s ≤ t) (c : t ≤ 1)
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) (y : uniform Y)
    (f : Commute X (π₀ (interval j s t))) (e : X*π₀ (interval j s t) = Y*π₀ (interval j s t)) :
    content (part (residual i o X) P) (interval j s t) =
      (t-s)/2 * rank (part (residual i o Y) P) := by
  rw [ProbabilityMask.replace i o g e f y,
    mass (part_has (graph_residual i o hy) hp) (invariant i o g y) j a b c]

#print axioms additive
#print axioms whole_side
#print axioms six
#print axioms test_piece
end Graviterra.ProbabilityPlane
end
