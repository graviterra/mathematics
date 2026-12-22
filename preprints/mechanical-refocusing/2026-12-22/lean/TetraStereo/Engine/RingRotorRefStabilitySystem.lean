import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityFormula

/-! # Physical systems at fixed linearization and bounded moment coordinates -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Transport

variable {R B m ε : ℝ} {Q : Type} [Fintype Q] {q : Q → Row P} {d : ℕ}

structure System (P : X →L[ℝ] X) (J : ι → X →L[ℝ] Y) (R : ℝ) where
  nodes : ι → Finset ℝ
  bonds : ι → ℝ → Bond X Y
  base : X →L[ℝ] X
  valid : Valid J nodes bonds
  symm : base.toLinearMap.IsSymmetric
  fixed : near nodes bonds base = P
  box : ∀ i u, u ∈ nodes i → u ≤ R

namespace System
variable (a b : System P J R)

def atoms (i : ι) : Atoms R where
  s := a.nodes i
  f := fun u => weight (a.bonds i u)
  pos := fun _ _ => weight_pos _
  box := fun u hu => ⟨(a.valid i u hu).2 ▸ inv_nonneg.mpr (sq_nonneg _), a.box i u hu⟩

def report (r : Row P) (h : ℝ) (j : ℕ) :=
  r.sample (splitField a.nodes a.bonds a.base a.symm).complete h j

def lowerData (j : ℕ) := data a.nodes a.bonds j

def Bounded (B : ℝ) := ∀ i, (a.atoms i).mass ≤ B

def error (r : Row P) (h : ℝ) (j : ℕ) :=
  r.bias J h j (b.lowerData j) - r.bias J h j (a.lowerData j)

theorem point (r : Row P) (ht : 0 < h) (j : ℕ) :
    b.report r h j - a.report r h j =
      (∑ i, r.matrix J h j i * gap (a.atoms i) (b.atoms i) j) + a.error b r h j := by
  unfold report
  rw [r.formula a.valid a.symm a.fixed ht, r.formula b.valid b.symm b.fixed ht,
    add_sub_add_comm,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub]
  rfl

theorem box_bound (hR : 0 ≤ R) (hB : 0 ≤ B) (hb : a.Bounded B) (j : ℕ) :
    ‖a.lowerData j‖ ≤ B*(1+R)^j := by
  have p : 0 ≤ B*(1+R)^j := by positivity
  simp only [pi_norm_le_iff_of_nonneg p,Real.norm_eq_abs]
  intro k i
  apply ((a.atoms i).moment_box k.val).trans
  apply mul_le_mul (hb i) _ (pow_nonneg hR _) hB
  exact (pow_le_pow_left₀ hR (by linarith : R ≤ 1+R) _).trans
    (pow_le_pow_right₀ (by linarith) k.isLt.le)

theorem diff_bound {j : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (lo : ∀ k < j, ∀ i, |gap (a.atoms i) (b.atoms i) k| ≤ D) :
    ‖b.lowerData j - a.lowerData j‖ ≤ D := by
  simp only [pi_norm_le_iff_of_nonneg hD, Real.norm_eq_abs]
  exact fun k i => lo k.val k.isLt i

end System

assert_kernel_only System.point
assert_kernel_only System.box_bound
assert_kernel_only System.diff_bound
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
