import TetraStereo.Combinatorics.ShortLoss
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Equal simplex volume and opposite reduction behavior

The six labels are the origin and five points in coordinate order.
The third point after the origin is either p e₃ or e₁ + e₂ + p e₃.
Both integer configurations have homogeneous determinant p. Reduction
identifies the former point with the origin, whereas the latter choice
leaves six distinct binary vectors. The examples work even at p = 2.
-/

namespace Zakharov.Short.Examples
open EmptySimplexPacking Finset

def points (p : ℕ) (keep : Bool) : Configuration (Fin 6) 5 := fun i j =>
  if j = 2 then (p : ℤ) * (if i = 3 then 1 else 0)
  else if i = 3 then (if keep = true ∧ j < 2 then 1 else 0)
  else if i = j.succ then 1 else 0

/-- Homogeneous columns in the order 1, x₁, …, x₅. -/
def matrix (p : ℕ) (keep : Bool) : Matrix (Fin 6) (Fin 6) ℤ :=
  (integerBase (points p keep)).submatrix id (finSuccEquiv 5)

theorem determinant (p : ℕ) (keep : Bool) : (matrix p keep).det = (p : ℤ) := by
  have lower : (matrix p keep).BlockTriangular OrderDual.toDual := by
    intro i j h
    change i < j at h
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) h).elim
    | succ j =>
      simp only [matrix,Matrix.submatrix_apply,integerBase,Matrix.of_apply,
        finSuccEquiv_succ,Option.elim_some,id_eq,points]
      by_cases hi : i = 3
      · rw [hi] at h
        have h2 : 2 < j := Fin.succ_lt_succ_iff.mp h
        simp [hi,h2.ne',not_lt_of_ge h2.le]
      · simp [hi,h.ne]
  have diag (i : Fin 6) : matrix p keep i i = if i = 3 then (p : ℤ) else 1 := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [matrix,Matrix.submatrix_apply,integerBase,Matrix.of_apply,
        finSuccEquiv_succ,Option.elim_some,id_eq,points]
      by_cases hi : i = 2
      · subst i
        exact mul_one _
      · have h3 : i.succ ≠ 3 := (Fin.succ_injective _).ne hi
        simp [hi,h3]
  rw [Matrix.det_of_lowerTriangular _ lower]
  simp [diag]

private theorem distinguish : ∀ keep : Bool, ∀ i j : Fin 6,
    (∀ k, points 1 keep i k = points 1 keep j k) → i = j := by decide +kernel

private theorem bit : ∀ keep : Bool, ∀ i j,
    points 1 keep i j = 0 ∨ points 1 keep i j = 1 := by decide +kernel

/-- Dividing the third coordinate by p restores binary coordinates
separating every pair of labels. -/
theorem unit (p : ℕ) (hp : p ≠ 0) (keep : Bool) : UnitConfig (points p keep) := by
  intro w hw
  obtain ⟨i,j,hne⟩ := w.mixed
  apply hne
  apply distinguish keep
  intro k
  have h : w.agrees (fun i => points 1 keep i k) := by
    by_cases hk : k = 2
    · apply Comparison.agrees.cancel (show (p : ℤ) ≠ 0 by exact_mod_cast hp)
      simpa [points,hk] using hw k
    · simpa [points,hk] using hw k
  rcases h.integral.binary (fun i => bit keep (w.left i) k) with h0|h1
  · exact (h0 i).trans (h0 j).symm
  · exact (h1 i).trans (h1 j).symm

/-- A coordinatewise binary configuration of distinct points is hollow
after reduction. A mixed zero sum would give an integral average for
each bit, forcing that bit to be constant on the list. -/
theorem binary_hollow {ι : Type} {d : ℕ} (p : ℕ) (X : Configuration ι d)
    (hb : ∀ i j, X i j = 0 ∨ X i j = 1)
    (hi : ∀ i j, (∀ k, X i k = X j k) → i = j) : Hollow p (reduce p X) := by
  intro f hz i j
  by_contra hn
  let w : Comparison ι := {
    len := p, left := f, mixed := ⟨i,j,hn⟩, terms := Unit, right := fun _ => f i
    support := fun _ => ⟨i,rfl⟩, coeff := fun _ => 1, mass := by simp }
  apply hn
  apply hi
  intro k
  have h : w.Integral (fun a => X a k) := by
    change (p : ℤ) ∣ ∑ l, X (f l) k
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sum]
    simpa only [reduce,Finset.sum_apply,Pi.zero_apply] using congrFun hz k
  rcases h.binary (fun l => hb (f l) k) with h0|h1
  · exact (h0 i).trans (h0 j).symm
  · exact (h1 i).trans (h1 j).symm

theorem kept (p : ℕ) : Hollow p (reduce p (points p true)) := by
  have he : reduce p (points p true) = reduce p (points 0 true) := by
    funext i j
    by_cases hj : j = 2 <;> simp [reduce,points,hj]
  rw [he]
  exact binary_hollow p _ (by decide +kernel) (by decide +kernel)

theorem collapsed (p : ℕ) [Fact p.Prime] : ¬ Hollow p (reduce p (points p false)) := by
  intro h
  have inj := hollow_injective (Fact.out : p.Prime).two_le
    (fun x => by funext j; simp [Pi.smul_apply,nsmul_eq_mul]) h
  apply (show (0 : Fin 6) ≠ 3 by decide)
  apply inj
  funext j
  have hj : (0 : Fin 6) ≠ j.succ := Fin.succ_ne_zero j |>.symm
  by_cases hk : j = 2 <;> simp [reduce,points,hj,hk]

/-- For every prime the same nonzero normalized determinant occurs
with both possible reduction outcomes. -/
theorem opposite_reductions (p : ℕ) [Fact p.Prime] :
    (∀ keep, UnitConfig (points p keep) ∧ (matrix p keep).det = (p : ℤ)) ∧
      Hollow p (reduce p (points p true)) ∧ ¬ Hollow p (reduce p (points p false)) :=
  ⟨fun keep => ⟨unit p (Fact.out : p.Prime).ne_zero keep,determinant p keep⟩,
    kept p,collapsed p⟩

assert_kernel_only determinant
assert_kernel_only unit
assert_kernel_only binary_hollow
assert_kernel_only kept
assert_kernel_only collapsed
assert_kernel_only opposite_reductions
#print axioms Zakharov.Short.Examples.opposite_reductions

end Zakharov.Short.Examples
