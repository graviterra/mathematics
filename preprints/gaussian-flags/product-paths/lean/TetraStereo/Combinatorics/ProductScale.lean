import TetraStereo.Combinatorics.ProductPath
import TetraStereo.Combinatorics.LossAddAffine

/-! # Time dilation of paths before or after forming products

Use positive scale factors so that the rescaled threshold is literally
t / a. The intrinsic reading law follows from the affine path theorem,
which already handles changes in the chosen digit chart.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype Radix GridMetric SignedSelection
noncomputable section

def dilate {A : Type*} (P : ℝ → Setoid A) (a t : ℝ) := P (t / a)

theorem affine_zero {A : Type*} (P : ℝ → Setoid A) (a : ℝ) :
    CubeChart.affine P a 0 = dilate P a := by
  funext t
  simp [CubeChart.affine,dilate]

theorem dilate_path {A : Type*} {P : ℝ → Setoid A} (p : Path P) (a : ℝ) (ha : 0 < a) :
    Path (dilate P a) := by
  rw [← affine_zero]
  exact CubeChart.affine_path p ha 0

theorem dilate_product {ι : Type} {A : ι → Type} (P : ∀ i, ℝ → Setoid (A i)) (a : ℝ) :
    dilate (productPath P) a = productPath (fun i => dilate (P i) a) := rfl

theorem dilate_transport {A : Type*} (P : ℝ → Setoid A) (f : Equiv.Perm A) (a : ℝ) :
    dilate (CubeChart.transport P f) a = CubeChart.transport (dilate P a) f := rfl

variable {S : Rules} (h : Output S) {A : Type} [Fintype A] [Nonempty A]
    (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ) {P : ℝ → Setoid A}
local notation "Z" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))

theorem reading_dilate (p : Path P) (a : ℝ) (ha : 0 < a) :
    reading h c u (dilate_path p a ha) = scale (Z) a (reading h c u p) := by
  simpa only [affine_zero] using dilation h c u p ha

#print axioms dilate_path
#print axioms dilate_product
#print axioms dilate_transport
#print axioms reading_dilate
end
end Graviterra.LossGrid
