import TetraStereo.Combinatorics.ShortSource
import TetraStereo.Combinatorics.ShortTarget

/-!
# Exact support of a failed comparison at one node

The normalized multiplicities may vanish off the list. Each child in a
descent argument can therefore retain precisely the labels it needs.
-/

namespace Zakharov.ShortMass
open Short

variable {ι : Type} [Fintype ι] {n t d p : ℕ} {A : Matrix (Fin (t+1)) ι ℤ}

/-- A vanishing sum in the prime field gives a probability vector
on the listed labels with integral averages on the saturated span. -/
theorem prime [Fact p.Prime] (hA : Rows n A) (hp : cost n t < p)
    (X : ι → Fin d → ZMod p) (hf : ∀ i, affine X (A.row i))
    (f : Fin p → ι) (hz : ∑ i, X (f i) = 0) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ integral A w ∧
      ∀ i, 0 < w i ↔ ∃ j, f j = i := by
  obtain ⟨w,hnn,hsupp,hm,hw⟩ := ShortTarget.prime_support A (bounds n t) hA.bound
    hA.independent ((product n t).trans_lt hp) X hf f hz
  exact ⟨w,hnn,hm,hw,hsupp⟩

/-- The left list of a rational comparison gives the same conclusion,
with no quantitative or independence condition on the rows. -/
theorem rational (A : Matrix (Fin (t+1)) ι ℤ) (X : Configuration ι d)
    (hf : ∀ i, affine (fun j k => (X j k : ℚ)) (A.row i))
    (q : Comparison ι) (hz : ∀ j, q.agrees (fun i => X i j)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ integral A w ∧
      ∀ i, 0 < w i ↔ ∃ j, q.left j = i := by
  obtain ⟨w,hnn,hsupp,hm,hw⟩ := ShortTarget.rational_support A X hf q hz
  exact ⟨w,hnn,hm,hw,hsupp⟩

assert_kernel_only prime
assert_kernel_only rational
end Zakharov.ShortMass
