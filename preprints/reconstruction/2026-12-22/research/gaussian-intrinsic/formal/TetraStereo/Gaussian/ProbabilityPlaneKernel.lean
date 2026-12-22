import TetraStereo.Gaussian.ProbabilityPlaneDecomposition

/-!
# Graviterra — masses of the four actions in the diagonal operator

An arbitrary common arithmetic experiment sees identity with mass a,
doubling with mass b and equal shares of U and U+1 elsewhere.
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

namespace Hypotheses
variable (h : Hypotheses D U) {s t : ℝ} {A B : Region}

variable (x : Point) {J K : Type} [Fintype J] [Fintype K]
  {P : Set (J → Space (gaussian I u hu))} (i o : K → J)
  (hp : (ambient (gaussian I u hu)).alg.has P) (d : stable I u hu P)

theorem invariant_piece (A : Region) : Commute (h.initial x).val (π₀ A) :=
  congrArg Subtype.val (h.stable_initial x A).eq

def commonMap (Y : h.RingOf) := ∀ f, Commute Y (h.selectRows f)

theorem one : h.commonMap 1 := fun _ => Commute.one_left _

theorem two : h.commonMap (1+1) := fun f => (h.one f).add_left (h.one f)

theorem gen : h.commonMap h.generator := fun _ => (h.central _).symm

theorem shifted : h.commonMap (h.generator+1) := fun f => (h.gen f).add_left (h.one f)

include hp d in
theorem contribution {i' : Bool} (a : 0 ≤ s) (b : s ≤ t) (c : t ≤ 1)
    {Y : h.RingOf} (g : h.commonMap Y)
    (e : h.initial x * h.band i' s t = Y * h.band i' s t) :
    content (part (residual i o (h.initial x).val) P) (interval i' s t) =
      (t-s)/2 * rank (part (residual i o Y.val) P) :=
  test_piece hp i o d a b c Y.property.1 (fun f => congrArg Subtype.val (g f).eq)
    (h.invariant_piece x _) (congrArg Subtype.val e)

private theorem assembly (p : Point) (A B C F : ℝ) :
    ((p.left-0)/2*B+(p.total-p.left)/2*A+(1-p.total)/2*C) +
    ((p.right-0)/2*A+(p.total-p.right)/2*B+(1-p.total)/2*F) =
    p.a*A+p.b*B+(1-p.a-p.b)/2*(C+F) := by
  unfold Point.total
  rw [sub_eq_iff_eq_add.mp p.balance]
  ring

include hp d in
theorem rank_formula :
    rank (part (residual i o (h.initial x).val) P) =
      x.a * rank (part (residual i o (1 : h.RingOf).val) P) +
      x.b * rank (part (residual i o (1+1 : h.RingOf).val) P) +
      (1-x.a-x.b)/2 * (rank (part (residual i o h.generator.val) P) +
        rank (part (residual i o (h.generator+1).val) P)) := by
  have m := part_has (graph_residual i o (h.initial x).property.1) hp
  have y (A : Region) := send i o (T := π₀ A) (d _) (h.invariant_piece x A).eq
  obtain ⟨l₁,l₂,l₃⟩ := h.values_left x
  obtain ⟨r₁,r₂,r₃⟩ := h.values_right x
  rw [six m y x,portions,portions,
    h.contribution x i o hp d le_rfl x.left_ok.1 x.left_ok.2 h.two l₁,
    h.contribution x i o hp d x.left_ok.1 x.left_le x.total_le h.one l₂,
    h.contribution x i o hp d x.total_ok.1 x.total_le le_rfl h.gen l₃,
    h.contribution x i o hp d le_rfl x.right_ok.1 x.right_ok.2 h.one r₁,
    h.contribution x i o hp d x.right_ok.1 x.right_le x.total_le h.two r₂,
    h.contribution x i o hp d x.total_ok.1 x.total_le le_rfl h.shifted r₃]
  exact assembly x _ _ _ _

#print axioms invariant_piece
#print axioms one
#print axioms two
#print axioms gen
#print axioms shifted
#print axioms contribution
#print axioms rank_formula

end Hypotheses
end Graviterra.ProbabilityPlane
end
