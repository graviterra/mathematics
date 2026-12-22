import TetraStereo.Gaussian.ProbabilityMaskPortions
import TetraStereo.Gaussian.ShearDyadicRows
import TetraStereo.Gaussian.ScalarTransport

/-!
# Graviterra — mixing three operators on the same Gaussian space

Only the prefix indices change. The old diagram and the given ultrafilter
remain fixed throughout the construction.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter ScalarTable ScalarTerms
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {a b : ℝ} {A B : Region}
  {X Y Z : AddMonoid.End (Space (gaussian I u hu))}
  {D : Old (Space (gaussian I u hu))}
local notation "S" => gaussian I u hu
local notation "op" => operation I u hu
local notation "π₀" => proj I u hu

def rest (A B : Region) : Region := fun n => (A n ∪ B n)ᶜ

def uniform (X : AddMonoid.End (Space S)) := ∀ f, Commute X (op f)

def mix (A B : Region) (X Y Z : AddMonoid.End (Space S)) :=
  X * π₀ A + Y * π₀ B + Z * π₀ (rest A B)

theorem has_sum (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) :
    (ambient S).alg.has (ScalarTerms.graph (X + Y)) := by
  let C : Bool → AddMonoid.End (Space S) := fun i => if i then X else Y
  have h : ∀ i, (ambient S).alg.has (ScalarTerms.graph (C i)) := by
    rintro (_|_)
    · exact hy
    exact hx
  have q := OrbitTest.graph_sum (ranks S) h
  rw [Fintype.sum_bool] at q
  exact q

theorem evaluation (A B : Region) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) (hz : (ambient S).alg.has (ScalarTerms.graph Z)) :
    (ambient S).alg.has (ScalarTerms.graph (mix A B X Y Z)) :=
  has_sum (has_sum (OrbitTest.graph_mul hx (has _ _ _ _))
    (OrbitTest.graph_mul hy (has _ _ _ _))) (OrbitTest.graph_mul hz (has _ _ _ _))

theorem keeps (A B : Region) (hd : InAmbient (ambient S) D)
    (h : ∀ f, Preserves D (op f)) (x : Preserves D X) (y : Preserves D Y) (z : Preserves D Z) :
    Preserves D (mix A B X Y Z) := by
  intro J _ P hp v hv
  have add' {w l : J → Space S} (hw : w ∈ P) (hl : l ∈ P) : w+l ∈ P := by
    have b := (ambient S).diff (hd hp) hw ((ambient S).diff (hd hp) ((ambient S).zero (hd hp)) hl)
    rwa [zero_sub,sub_neg_eq_add] at b
  have c (C : Region) : π₀ C ∘ v ∈ P := h _ hp _ hv
  exact add' (add' (x hp _ (c A)) (y hp _ (c B))) (z hp _ (c (rest A B)))

theorem complement_proj (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ atTop) (A : Region) :
    proj I u hu A + proj I u hu (fun n => (A n)ᶜ) = 1 := by
  rw [← plus I u hu (A := A) (B := fun n => (A n)ᶜ) (fun _ => disjoint_compl_right),
    show (fun n => A n ∪ (A n)ᶜ) = (fun _ => Finset.univ) from funext fun _ => by simp,top]

theorem total (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ atTop) (d : ∀ n, Disjoint (A n) (B n)) :
    proj I u hu A + proj I u hu B + proj I u hu (rest A B) = 1 := by
  rw [← plus I u hu d]
  exact complement_proj _ _ _ _

theorem left_rest (A B : Region) (n : ℕ) : Disjoint (A n) (rest A B n) :=
  Finset.disjoint_left.mpr fun _ h k => Finset.mem_compl.mp k (Finset.mem_union_left _ h)

theorem right_rest (A B : Region) (n : ℕ) : Disjoint (B n) (rest A B n) :=
  Finset.disjoint_left.mpr fun _ h k => Finset.mem_compl.mp k (Finset.mem_union_right _ h)

private theorem on_part {R : Type} [Ring R] (x y z p q r t : R) :
    (x*p+y*q+z*r)*t = x*(p*t)+y*(q*t)+z*(r*t) := by
  rw [add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]

private theorem on_first {R : Type} [Ring R] (x y z p : R) :
    x*p+y*0+z*0 = x*p := by simp

private theorem on_second {R : Type} [Ring R] (x y z p : R) :
    x*0+y*p+z*0 = y*p := by simp

private theorem on_third {R : Type} [Ring R] (x y z p : R) :
    x*0+y*0+z*p = z*p := by simp

variable (d : ∀ n, Disjoint (A n) (B n))
include d

theorem restrict_left (X Y Z : AddMonoid.End (Space S)) :
    mix A B X Y Z * π₀ A = X * π₀ A := by
  refine (on_part X Y Z (π₀ A) (π₀ B) (π₀ (rest A B)) (π₀ A)).trans ?_
  rw [inside I u hu (A := A) (B := A) (fun _ => Finset.Subset.refl _),
    outside I u hu (fun n => (d n).symm),outside I u hu (fun n => (left_rest A B n).symm),
    on_first]

theorem restrict_middle (X Y Z : AddMonoid.End (Space S)) :
    mix A B X Y Z * π₀ B = Y * π₀ B := by
  refine (on_part X Y Z (π₀ A) (π₀ B) (π₀ (rest A B)) (π₀ B)).trans ?_
  rw [inside I u hu (A := B) (B := B) (fun _ => Finset.Subset.refl _),
    outside I u hu d,outside I u hu (fun n => (right_rest A B n).symm),
    on_second]

omit d in
theorem restrict_right (A B : Region) (X Y Z : AddMonoid.End (Space S)) :
    mix A B X Y Z * π₀ (rest A B) = Z * π₀ (rest A B) := by
  refine (on_part X Y Z (π₀ A) (π₀ B) (π₀ (rest A B)) (π₀ (rest A B))).trans ?_
  rw [inside I u hu (A := rest A B) (B := rest A B) (fun _ => Finset.Subset.refl _),
    outside I u hu (left_rest A B),outside I u hu (right_rest A B),
    on_third]

#print axioms has_sum
#print axioms evaluation
#print axioms keeps
#print axioms complement_proj
#print axioms total
#print axioms restrict_left
#print axioms restrict_middle
#print axioms restrict_right

end Graviterra.ProbabilityMask
end
