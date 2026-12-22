import TetraStereo.Gaussian.Count
import TetraStereo.Gaussian.Amplification
import TetraStereo.Gaussian.Tail
import TetraStereo.Gaussian.Obstruction
import TetraStereo.Gaussian.Rates

/-! Final statements for three observers and arbitrarily many observers.
The path-to-lattice identifications are hypotheses, explicit in both results. -/
noncomputable section
open MeasureTheory Filter Topology Real
namespace Gaussian.Witness
open Obstruction Tail
variable {L Ω : Type*} [Lattice L] {d : L → ℝ} {H U V W : L} {μ : Set Ω → ℝ}

theorem three (mono : Monotone d)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (hH : d H = q) (hU : d U = p) (hV : d V = p) (hW : d W = p)
    (uv : Splits H U V) (uw : Splits H U W) (vw : Splits H V W)
    (buv : d (U ⊓ V) = p^2) (buw : d (U ⊓ W) = p^2) (bvw : d (V ⊓ W) = p^2)
    (measure : Monotone μ)
    (add : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) :
    ¬ ∃ A B C : Set Ω, μ A = p ∧ μ B = p ∧ μ C = p ∧
      μ (A ∩ B) = p^2 ∧ μ (A ∩ C) = p^2 ∧ μ (B ∩ C) = p^2 ∧ μ (A ∪ B ∪ C) = d (U ⊔ V ⊔ W) :=
  no_set_model mono modular hH hU hV hW uv uw vw buv buw bvw gap measure add

#print axioms three
end Gaussian.Witness

namespace Gaussian.Witness
variable {L : Type*} [Lattice L] [OrderBot L] {d : L → ℝ}
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {Space : ℕ → Type*} [∀ n, MeasurableSpace (Space n)]
    {μ : ∀ n, Measure (Space n)} [∀ n, IsProbabilityMeasure (μ n)]

theorem many (mono : Monotone d) (nonneg : ∀ x, 0 ≤ d x)
    (modular : ∀ x y, d (x ⊔ y) + d (x ⊓ y) = d x + d y)
    (H : ℕ → L) (U : ∀ n, I n → L)
    {p e : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (Npos : ∀ n, 0 < Fintype.card (I n)) (ppos : ∀ n, 0 < p n)
    (size : ∀ n : ℕ, 5 ≤ n → exp (20 * (n : ℝ)^2) ≤ Fintype.card (I n) ∧
      (Fintype.card (I n) : ℝ) ≤ 2 * exp (20 * (n : ℝ)^2))
    (single : ∀ n : ℕ, 5 ≤ n → c * exp (-((6 * (n : ℝ) + 1)^2) / 2) ≤ p n)
    (common : ∀ n : ℕ, 5 ≤ n → d (H n) ≤ exp (-((n : ℝ)^2)))
    (small : ∀ n : ℕ, 5 ≤ n → 0 ≤ e n ∧ e n ≤ exp (-25 * (n : ℝ)^2))
    (escape : ∀ n i, d (U n i) - d (H n ⊓ U n i) ≤ e n)
    {A : ∀ n, I n → Set (Space n)}
    (meas : ∀ n i, MeasurableSet (A n i))
    (mass : ∀ n i, (μ n).real (A n i) = p n)
    (pair : ∀ n i j, i ≠ j → (μ n).real (A n i ∩ A n j) = p n ^ 2) :
    Tendsto (fun n => (μ n).real (⋃ i, A n i) - d (Finset.univ.sup (U n))) atTop (𝓝 1) := by
  have rates := Rates.squeeze (N := fun n => (Fintype.card (I n) : ℝ))
      (q := fun n => d (H n)) hc size single (fun n hn => ⟨nonneg _,common n hn⟩) small
  refine Amplification.separation ?_ ?_ (fun n => nonneg _)
    (fun n => measureReal_le_one) rates.1 rates.2.1 rates.2.2
  · intro n
    simpa using Amplification.cover d mono modular (H n) (U n) (e n) (escape n) Finset.univ
  · intro n
    exact Count.miss_le (Npos n) (ppos n) (meas n) (mass n) (pair n)

#print axioms many
end Gaussian.Witness
