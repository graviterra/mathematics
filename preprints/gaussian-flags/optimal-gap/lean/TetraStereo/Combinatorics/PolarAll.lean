import TetraStereo.Combinatorics.PolarFrames
import TetraStereo.Combinatorics.PolarMean

/-! Transfer one rank square to every incidence of the binary plane.
The affine actions on points and functionals differ by the anchor offset. -/
namespace Graviterra.PolarSquare.Binary
open PolarMean
noncomputable section

def A (l : Fin 7) (j : Fin 3) (a : Fin 7) := anchor l j + 2 ^ j.val * a
def B (l : Fin 7) (j : Fin 3) (a : Fin 7) := l + 2 ^ j.val * a

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3500000 in
theorem relabel : ∀ l j a b, (On (A l j a) (B l j b) ↔ On a b) ∧
    (A l j a = A l j b → a = b) ∧ (B l j a = B l j b → a = b) := by decide

set_option maxRecDepth 5000 in
theorem slot : ∀ l j,
    A l j 0 = anchor l j ∧ A l j 2 = y (anchor l j) (j+1) false ∧
    A l j 6 = y (anchor l j) (j+1) true ∧ A l j 4 = y (anchor l j) (j+2) false ∧
    A l j 5 = y (anchor l j) (j+2) true ∧ B l j 0 = l ∧ B l j 1 = x l (j+1) false ∧
    B l j 5 = x l (j+1) true ∧ B l j 2 = x l (j+2) false ∧ B l j 3 = x l (j+2) true := by
  decide

namespace Data
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (M : Data V)

def relocate (l : Fin 7) (j : Fin 3) : Data V where
  U a := M.U (A l j a)
  K b := M.K (B l j b)
  k := M.k
  pos := M.pos
  small := M.small
  high _ := M.high _
  low _ := M.low _
  indep a b h := M.indep _ _ (mt (relabel l j a b).2.1 h)
  dualIndep a b h := M.dualIndep _ _ (mt (relabel l j a b).2.2 h)
  opposite a b h := M.opposite _ _ (mt (relabel l j a b).1.mp h)
  frame a b c d n m p q := M.frame _ _ _ _ (mt (relabel l j a b).1.mp n)
    (mt (relabel l j c d).1.mp m) ((relabel l j a d).1.mpr p) ((relabel l j c b).1.mpr q)

def positive : Costs ℚ := fun a k =>
  distance (M.U (y a k false)) (M.U (y a k true)) (M.U a) M.k
def negative : Costs ℚ := fun l k =>
  distance (M.K (x l k false)) (M.K (x l k true)) (M.K l) M.k

theorem allSquares (l j) : 2 ≤ PolarMean.square M.positive M.negative l j := by
  have h := (M.relocate l j).frameSum
  obtain ⟨h₀,h₁,h₂,h₃,h₄,g₀,g₁,g₂,g₃,g₄⟩ := slot l j
  simp only [relocate,h₀,h₁,h₂,h₃,h₄,g₀,g₁,g₂,g₃,g₄] at h
  exact h

theorem binaryMean : 1/2 ≤ mean M.positive M.negative :=
  half _ _ M.allSquares


theorem equality (hp : ∀ r k, M.positive r k ≤ 1/2) (hn : ∀ l k, M.negative l k ≤ 1/2) :
    (∀ r k, M.positive r k = 1/2) ∧ (∀ l k, M.negative l k = 1/2) :=
  rigid _ _ M.allSquares hp hn


theorem divisible (hp : ∀ r k, M.positive r k ≤ 1/2) (hn : ∀ l k, M.negative l k ≤ 1/2) :
    4 ∣ M.cuts.mass := by
  have h := (M.equality hp hn).1 0 1
  have hc := M.cost_image (M.cuts.y false false) (M.cuts.y false true) M.cuts.P
  rw [M.imY,M.imY,M.imP] at hc
  have e : cost (M.cuts.y false false) (M.cuts.y false true) M.cuts.P M.cuts.mass = 1/2 :=
    hc.trans h
  rw [cost_eq _ _ _ _ (M.equalRow false),
    div_eq_iff (by exact_mod_cast M.massPos.ne' : (M.cuts.mass : ℚ) ≠ 0)] at e
  have s : (M.cuts.mass : ℚ) = 4 * (M.cuts.row false : ℚ) := by
    unfold Cuts.row
    linarith
  exact ⟨M.cuts.row false,by exact_mod_cast s⟩

#print axioms relabel
#print axioms slot
#print axioms allSquares
#print axioms binaryMean
#print axioms equality
#print axioms divisible
end Data
end
end Graviterra.PolarSquare.Binary
