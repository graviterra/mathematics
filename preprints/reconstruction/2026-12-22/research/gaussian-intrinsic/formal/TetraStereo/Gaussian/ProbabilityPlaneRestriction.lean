import TetraStereo.Gaussian.ProbabilityPlaneFormula

/-!
# Graviterra — restriction of the diagonal operator to the six intervals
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

namespace Hypotheses
variable (h : Hypotheses D U) {s t : ℝ} {A B : Region}

def band (i : Bool) (s t : ℝ) := h.piece (interval i s t)

theorem before (i : Bool) {r : ℝ} (a : t ≤ r) :
    h.partAt i r * h.band i s t = h.band i s t :=
  h.above (fun n => Finset.sdiff_subset.trans (nested i a n))

theorem after (i : Bool) {r : ℝ} (a : r ≤ s) :
    h.partAt i r * h.band i s t = 0 :=
  h.separate (fun n => Disjoint.mono_left (nested i a n) (disjoint i s t n))

theorem across {i j : Bool} (e : i ≠ j) (r s t : ℝ) :
    h.partAt i r * h.band j s t = 0 :=
  h.separate (fun n => Disjoint.mono_right Finset.sdiff_subset (opposite e r t n))

theorem stable_initial (x : Point) (A : Region) : Commute (h.initial x) (h.piece A) := by
  have a := h.commute (side true 1) A
  have b := (h.commute (side false x.left) A).sub_left (h.commute (side true x.right) A)
  have c := (h.central (h.piece A)).symm.sub_left (Commute.one_left _)
  have d := (h.commute (side false x.total) A).add_left (h.commute (side true x.total) A)
  exact (((Commute.one_left _).add_left a).add_left b).add_left
    (c.mul_left ((Commute.one_left _).sub_left d))

theorem on_left (x : Point) :
    h.initial x * h.band false s t =
      h.band false s t + h.partAt false x.left * h.band false s t +
      h.shift * (h.band false s t - h.partAt false x.total * h.band false s t) := by
  unfold initial plain base bias tail both
  rw [add_mul,add_mul,add_mul,one_mul,h.across (show true ≠ false by decide),add_zero,
    sub_mul,h.across (show true ≠ false by decide),sub_zero,mul_assoc,sub_mul,one_mul,add_mul,
    h.across (show true ≠ false by decide),add_zero]

theorem on_right (x : Point) (a : t ≤ 1) :
    h.initial x * h.band true s t =
      h.band true s t + h.band true s t - h.partAt true x.right * h.band true s t +
      h.shift * (h.band true s t - h.partAt true x.total * h.band true s t) := by
  unfold initial plain base bias tail both
  rw [add_mul,add_mul,add_mul,one_mul,h.before true a,sub_mul,
    h.across (show false ≠ true by decide),zero_sub,← sub_eq_add_neg,
    mul_assoc,sub_mul,one_mul,add_mul,h.across (show false ≠ true by decide),zero_add]

theorem values_left (x : Point) :
    h.initial x * h.band false 0 x.left = (1+1)*h.band false 0 x.left ∧
    h.initial x * h.band false x.left x.total = 1*h.band false x.left x.total ∧
    h.initial x * h.band false x.total 1 = h.generator*h.band false x.total 1 := by
  refine ⟨?_,?_,?_⟩
  · rw [h.on_left,h.before false le_rfl,h.before false x.left_le,
      sub_self,mul_zero,add_zero,add_mul,one_mul]
  · rw [h.on_left,h.after false le_rfl,h.before false le_rfl,
      sub_self,mul_zero,add_zero,add_zero,one_mul]
  rw [h.on_left,h.after false x.left_le,h.after false le_rfl,add_zero,sub_zero,
    shift,sub_mul,one_mul,add_sub_cancel]

theorem values_right (x : Point) :
    h.initial x * h.band true 0 x.right = 1*h.band true 0 x.right ∧
    h.initial x * h.band true x.right x.total = (1+1)*h.band true x.right x.total ∧
    h.initial x * h.band true x.total 1 = (h.generator+1)*h.band true x.total 1 := by
  refine ⟨?_,?_,?_⟩
  · rw [h.on_right x x.right_ok.2,h.before true le_rfl,h.before true x.right_le,
      sub_self,mul_zero,add_zero,add_sub_cancel_right,one_mul]
  · rw [h.on_right x x.total_ok.2,h.after true le_rfl,h.before true le_rfl,
      sub_self,mul_zero,add_zero,sub_zero,add_mul,one_mul]
  rw [h.on_right x le_rfl,h.after true x.right_le,h.after true le_rfl,sub_zero,sub_zero,
    shift,sub_mul,one_mul,add_mul,one_mul]
  abel

#print axioms before
#print axioms after
#print axioms across
#print axioms stable_initial
#print axioms on_left
#print axioms on_right
#print axioms values_left
#print axioms values_right

end Hypotheses
end Graviterra.ProbabilityPlane
end
