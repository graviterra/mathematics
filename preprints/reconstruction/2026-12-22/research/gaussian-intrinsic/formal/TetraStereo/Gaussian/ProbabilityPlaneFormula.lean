import TetraStereo.Gaussian.ProbabilityPlaneLocal
import TetraStereo.Gaussian.ProbabilityPlanePoint
import TetraStereo.Gaussian.ProbabilityPlaneThreshold

/-!
# Graviterra — one operator on the Gaussian space for every point

Moving total mass uses the paired change of basis. Moving the signed
difference of masses only changes one visible coordinate at a time.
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

def base := h.partAt true 1
def shift := h.generator - 1
def bias (x : Point) := h.partAt false x.left - h.partAt true x.right
def tail (x : Point) := 1 - h.both x.total
def initial (x : Point) := plain h.base h.shift (h.bias x) (h.tail x)
def solution (x : Point) := arranged h.base h.flip h.shift (h.bias x) (h.tail x)
def step := increment h.base h.flip h.shift
def adjust (x : Point) := correction h.base h.flip h.shift * h.tail x

theorem scheme : Exchange h.base h.flip h.shift := by
  refine ⟨h.under (fun _ => Finset.Subset.refl _),h.involution,?_,
    (h.central h.flip).symm.sub_left (Commute.one_left _)⟩
  have e : h.partAt false 1 = 1-h.partAt true 1 := eq_sub_of_add_eq h.pair
  unfold base
  rw [h.swap]
  exact congrArg (· * h.flip) e

theorem sum_move (t : ℝ) : Commute h.flip (h.both t) := by
  change h.flip * _ = _ * h.flip
  rw [both,mul_add,h.swap,h.swap,add_mul,add_comm]
  rfl

theorem cost_total (x y : Point) :
    h.norm (h.step * (h.both y.total - h.both x.total)) ≤ |y.total-x.total|/2 := by
  have f : h.flip * (h.partAt false y.total - h.partAt false x.total) =
      (h.partAt true y.total - h.partAt true x.total) * h.flip := by
    rw [mul_sub,h.swap,h.swap,sub_mul]
    rfl
  have a := h.product h.step (h.partAt false y.total - h.partAt false x.total) (1-h.flip)
  rw [h.gap_abs false x.total_ok y.total_ok] at a
  have b : h.both y.total - h.both x.total =
      (h.partAt false y.total - h.partAt false x.total) +
      (h.partAt true y.total - h.partAt true x.total) := by unfold both; abel
  rw [b,step,h.scheme.factor f]
  exact a

theorem cost_bias (x y : Point) :
    h.norm (h.bias x - h.bias y) ≤ |x.left-y.left|/2 + |y.right-x.right|/2 := by
  have a := h.bound (h.partAt false x.left - h.partAt false y.left)
    (h.partAt true y.right - h.partAt true x.right)
  rw [h.gap_abs false y.left_ok x.left_ok,h.gap_abs true x.right_ok y.right_ok] at a
  convert a using 2
  unfold bias
  abel

theorem upper (x y : Point) : distance (h.solution x).val (h.solution y).val ≤ x.delta y := by
  have e : h.solution x - h.solution y =
      h.bias x - h.bias y + h.step * (h.both y.total - h.both x.total) := by
    unfold solution arranged step tail
    simp only [mul_sub]
    abel
  rw [← h.value,e,← x.cost y]
  exact (h.bound _ _).trans (add_le_add (h.cost_bias x y) (h.cost_total x y))

#print axioms scheme
#print axioms sum_move
#print axioms cost_total
#print axioms cost_bias
#print axioms upper

end Hypotheses
end Graviterra.ProbabilityPlane
end
