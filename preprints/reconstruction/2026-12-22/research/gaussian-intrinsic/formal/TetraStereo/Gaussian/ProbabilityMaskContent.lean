import TetraStereo.Gaussian.ProbabilityMaskCoordinates
import TetraStereo.Gaussian.ProbabilityMaskPositions

/-!
# Graviterra — the restricted rank is a symmetric additive content
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter

variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {J : Type} [Fintype J]
  {P : Set (J → Space (gaussian I u hu))} {A B : Region}
local notation "S" => gaussian I u hu
local notation "op" => operation I u hu
local notation "π₀" => proj I u hu

def content (P : Set (J → Space S)) (A : Region) := rank (cut (π₀ A) P)

theorem bounded (hp : (ambient S).alg.has P) (A : Region) :
    0 ≤ content P A ∧ content P A ≤ rank P :=
  bounds hp (has _ _ _ A)

omit [Fintype J] in
theorem agree_content (P : Set (J → Space S)) (e : ∀ᶠ n in u, A n = B n) :
    content P A = content P B := by
  rw [content,content,agree I u hu e]

variable (hp : (ambient (gaussian I u hu)).alg.has P) (s : stable I u hu P)
include hp s

theorem add (h : ∀ n, Disjoint (A n) (B n)) :
    content P (fun n => A n ∪ B n) = content P A + content P B := by
  apply sum hp (has _ _ _ A) (has _ _ _ _) (s (fun n => MatrixSlots.select (B n)))
    (plus _ _ _ h)
  · exact inside _ _ _ (fun _ => Finset.subset_union_left)
  · exact over _ _ _ (fun _ => Finset.subset_union_right)
  exact outside _ _ _ h

theorem complement (A : Region) :
    content P (fun n => (A n)ᶜ) = rank P - content P A := by
  have h := add hp s (A := A) (B := fun n => (A n)ᶜ) (fun _ => disjoint_compl_right)
  have f : (fun n => A n ∪ (A n)ᶜ) = (fun _ => Finset.univ) := funext fun _ => by simp
  rw [f,content,top,unit] at h
  exact eq_sub_of_add_eq' h.symm

theorem comparison (h : ∀ n, (A n).card = (B n).card) : content P A ≤ content P B := by
  let e (n) := Classical.choice (match_card (h n))
  let l : Family := fun n => move (e n)
  let r : Family := fun n => move (e n).symm
  apply compare hp (has _ _ _ _) (has _ _ _ _) (graph _ _ _ l) (s r)
  rw [proj,proj,operation_mul,operation_mul]
  congr 1
  funext n p
  exact (follow (e n) p).symm

theorem symmetric (h : ∀ n, (A n).card = (B n).card) : content P A = content P B :=
  le_antisymm (comparison hp s h) (comparison hp s (fun n => (h n).symm))

#print axioms bounded
#print axioms agree_content
#print axioms add
#print axioms complement
#print axioms comparison
#print axioms symmetric

end Graviterra.ProbabilityMask
end
