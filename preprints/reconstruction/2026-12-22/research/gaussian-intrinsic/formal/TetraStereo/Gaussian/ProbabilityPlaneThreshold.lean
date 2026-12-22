import TetraStereo.Gaussian.ProbabilityPlaneAlgebra

/-!
# Graviterra — exact rank distance along either chain of thresholds

The same increase in rank holds on every invariant arithmetic premise.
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

def interval (i : Bool) (s t : ℝ) : Region := fun n => (side i t n) \ (side i s n)

theorem disjoint (i : Bool) (s t : ℝ) (n : ℕ) :
    Disjoint (side i s n) (interval i s t n) :=
  Finset.disjoint_left.mpr fun _ hp hq => (Finset.mem_sdiff.mp hq).2 hp

theorem extend (i : Bool) {s t : ℝ} (e : s ≤ t) :
    (fun n => side i s n ∪ interval i s t n) = side i t := by
  funext n
  exact Finset.union_sdiff_of_subset (nested i e n)

theorem mass {J : Type} [Fintype J] {P : Set (J → Space S)}
    (hp : (ambient S).alg.has P) (d : stable I u hu P)
    (i : Bool) {s t : ℝ} (x : 0 ≤ s) (y : s ≤ t) (z : t ≤ 1) :
    content P (interval i s t) = (t-s)/2 * rank P := by
  have e := ProbabilityMask.add hp d (disjoint i s t)
  rw [extend i y,(proportion i (x.trans y) z).scales hp d,
    (proportion i x (y.trans z)).scales hp d] at e
  linarith only [e]

theorem empty (i : Bool) (n : ℕ) : side i 0 n = ∅ := by
  ext p
  simp [side_mem,ProbabilityMask.count]

theorem from_zero (i : Bool) (t : ℝ) : interval i 0 t = side i t := by
  funext n
  simp [interval,empty]

namespace Hypotheses
variable (h : Hypotheses D U) {s t : ℝ} {A B : Region}

def norm (X : h.RingOf) := size (hd := h.inside) (U := U) X

theorem value (X Y : h.RingOf) : h.norm (X-Y) = distance X.val Y.val :=
  size_sub (hd := h.inside) (U := U) X Y

theorem reverse (X Y : h.RingOf) : h.norm (X-Y) = h.norm (Y-X) :=
  size_swap (hd := h.inside) (U := U) X Y

theorem product (X Y Z : h.RingOf) : h.norm (X*Y*Z) ≤ h.norm Y :=
  size_prod (hd := h.inside) (U := U) X Y Z

theorem bound (X Y : h.RingOf) : h.norm (X+Y) ≤ h.norm X + h.norm Y :=
  size_add (hd := h.inside) (U := U) X Y

theorem gap (i : Bool) (e : s ≤ t) :
    h.partAt i t - h.partAt i s = h.piece (interval i s t) := by
  have z := h.union (disjoint i s t)
  rw [extend i e] at z
  exact sub_eq_of_eq_add' z

theorem gap_norm (i : Bool) (x : 0 ≤ s) (y : s ≤ t) (z : t ≤ 1) :
    h.norm (h.partAt i t - h.partAt i s) = (t-s)/2 := by
  rw [h.gap i y]
  have k : rank (univ : Set (Unit → Space S)) = Fintype.card Unit := (ranks _).whole
  have m := mass (P := (univ : Set (Unit → Space S))) (ambient S).alg.full
    (fun _ _ _ => mem_univ _) i x y z
  rw [k,Fintype.card_unit,Nat.cast_one,mul_one] at m
  exact m

theorem gap_abs (i : Bool) (x : s ∈ Icc (0:ℝ) 1) (y : t ∈ Icc (0:ℝ) 1) :
    h.norm (h.partAt i t - h.partAt i s) = |t-s|/2 := by
  rcases le_total s t with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e),h.gap_norm i x.1 e y.2]
  rw [h.reverse,h.gap_norm i y.1 e x.2,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)]

#print axioms extend
#print axioms mass
#print axioms empty
#print axioms from_zero
#print axioms value
#print axioms reverse
#print axioms product
#print axioms bound
#print axioms gap
#print axioms gap_norm
#print axioms gap_abs

end Hypotheses
end Graviterra.ProbabilityPlane
end
