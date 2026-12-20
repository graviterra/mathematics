import TetraStereo.Combinatorics.CubeAdaptPaths
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Fintype.Sort

/-! # Expand the digits of a product into ordered rows of bits -/
namespace Graviterra.LossGrid
open CubeAdapt Fintype
open scoped Classical
noncomputable section
variable {m N : ℕ} (b : Fin m → ℕ)

abbrev Slot := Σ i, Fin (b i)

def slots (h : ∑ i, b i = N) : Fin N ≃ Slot b :=
  (monoEquivOfFin (Lex (Slot b)) (by
    rw [← card_congr toLex]
    simp [Slot,card_sigma,h])).toEquiv.trans toLex.symm

lemma slots_mono (h : ∑ i, b i = N) : Monotone fun i => (slots b h i).1 := by
  intro i j ij
  have t : toLex (slots b h i) ≤ toLex (slots b h j) := by
    unfold slots
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
    exact (monoEquivOfFin (Lex (Slot b)) (by rw [← card_congr toLex]; simp [Slot,card_sigma,h])).monotone ij
  change Sigma.Lex (· < ·) (fun _ => (· ≤ ·)) (slots b h i) (slots b h j) at t
  rcases Sigma.lex_iff.mp t with z|⟨z,_⟩
  · exact z.le
  exact le_of_eq z

def flatten (h : ∑ i, b i = N) : (∀ i, Word (b i)) ≃ Word N where
  toFun x j := x (slots b h j).1 (slots b h j).2
  invFun y i j := y ((slots b h).symm ⟨i,j⟩)
  left_inv := by
    intro x
    funext i j
    dsimp only
    rw [Equiv.apply_symm_apply]
  right_inv := by
    intro y
    funext i
    simp

def repeatLoss (h : ∑ i, b i = N) (t : Fin m → ℝ) (j : Fin N) := t (slots b h j).1

lemma visible (h : ∑ i, b i = N) (t : Fin m → ℝ) (a : ℝ) (x y : ∀ i, Word (b i)) :
    (∀ j, a ≤ repeatLoss b h t j → flatten b h x j = flatten b h y j) ↔
      ∀ i, a ≤ t i → x i = y i := by
  constructor
  · intro z i hi
    funext l
    let bit (p : Slot b) (w : ∀ i, Word (b i)) := w p.1 p.2
    have z' (j : Fin N) : a ≤ t (slots b h j).1 →
        bit (slots b h j) x = bit (slots b h j) y := z j
    have v := z' ((slots b h).symm ⟨i,l⟩)
    rw [Equiv.apply_symm_apply] at v
    exact v hi
  intro z j hj
  exact congrFun (z _ hj) _

lemma expanded_sum (h : ∑ i, b i = N) (f : Fin m → ℝ) :
    ∑ j, f (slots b h j).1 = ∑ i, (b i : ℝ) * f i := by
  rw [Equiv.sum_comp (slots b h) (fun p => f p.1)]
  simp [Slot,Fintype.sum_sigma]

#print axioms slots_mono
#print axioms visible
#print axioms expanded_sum
end
end Graviterra.LossGrid
