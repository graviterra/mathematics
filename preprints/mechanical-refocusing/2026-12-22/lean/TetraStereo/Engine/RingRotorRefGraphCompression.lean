import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphSign

/-! # Compression to a single spatial vector and two adjacent vertices -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
variable {p : ι → Stretch} {Ω : Type}
variable {C : ι → Y →L[ℝ] Y}

namespace Graph

/-- Physical Gram law. The two positive coefficients at each edge are
the inverse masses at its ends. No choice of vertex coordinates is needed. -/
def MassGram (B : Bipartite Ω J) : Prop :=
  ∀ j, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ i, B.gram j i = a * B.s (B.L j) i ^ 2 + b * B.s (B.R j) i ^ 2

def edge (p : ι → Stretch) (C : ι → Y →L[ℝ] Y) (i : ι) (y : Y) : ℝ :=
  (p i).k * ‖y‖^2 + ⟪y,C i y⟫_ℝ

theorem quadratic_form (x : X) :
    ∑ i, edge p C i (J i x) = -⟪x,(Stretch.stiffness J p + -load J C) x⟫_ℝ := by
  simp only [edge,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,load_apply,
    Stretch.stiffness,linearBonds_apply,assembled,inner_add_right,inner_neg_right,
    inner_sum,ContinuousLinearMap.adjoint_inner_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,neg_mul,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  ring

omit [FiniteDimensional ℝ Y] [Fintype ι] in
theorem edge_mul (i : ι) (t : ℝ) (z : Y) : edge p C i (t • z) = t^2 * edge p C i z := by
  simp only [edge,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,map_smul,
    real_inner_smul_left,real_inner_smul_right]
  ring

variable (B : Bipartite Ω J)

include B in
theorem vertex (hp : ∀ x, 0 ≤ ∑ i, edge p C i (J i x)) (v : Ω) (z : Y) :
    0 ≤ ∑ i, B.s v i ^ 2 * edge p C i z := by
  simpa only [B.shift,edge_mul] using hp (B.move v z)

theorem paired (hp : ∀ x, 0 ≤ ∑ i, edge p C i (J i x)) (j : ι) (z : Y) :
    2 * edge p C j z ≤ (∑ i, B.s (B.L j) i ^ 2 * edge p C i z) +
        ∑ i, B.s (B.R j) i ^ 2 * edge p C i z := by
  classical
  have a := hp (B.move (B.L j) z + B.move (B.R j) z)
  simp only [map_add,B.shift,← add_smul,edge_mul] at a
  have b : ∑ i, (-2 * B.s (B.L j) i * B.s (B.R j) i) * edge p C i z = 2 * edge p C j z := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [B.left,B.right]; ring
    intro i _ hij
    by_cases l : B.s (B.L j) i = 0
    · simp [l]
    by_cases r : B.s (B.R j) i = 0
    · simp [r]
    exact (hij (B.inj j i ((B.ends _ _ l).resolve_right (B.apart j i))
      ((B.ends _ _ r).resolve_left (B.apart i j).symm)).symm).elim
  rw [← b,← Finset.sum_add_distrib,← sub_nonneg,← Finset.sum_sub_distrib]
  convert a using 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem control (m : MassGram B) (j : ι) :
    ∃ t : ℝ, 0 < t ∧ ∀ (p : ι → Stretch) (C : ι → Y →L[ℝ] Y),
    (∀ x, 0 ≤ ∑ i, edge p C i (J i x)) → ∀ z,
      0 ≤ (∑ i, B.gram j i * edge p C i z) ∧
      t * edge p C j z ≤ ∑ i, B.gram j i * edge p C i z := by
  obtain ⟨a,b,ha,hb,h⟩ := m j
  refine ⟨min a b * 2,mul_pos (lt_min ha hb) (by norm_num),?_⟩
  intro p C hp z
  have l := vertex B hp (B.L j) z
  have r := vertex B hp (B.R j) z
  simp only [h,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  refine ⟨add_nonneg (mul_nonneg ha.le l) (mul_nonneg hb.le r),?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (paired B hp j z) (lt_min ha hb).le)
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) l)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) r)

assert_kernel_only MassGram
assert_kernel_only edge
assert_kernel_only quadratic_form
assert_kernel_only edge_mul
assert_kernel_only vertex
assert_kernel_only paired
assert_kernel_only control
end Graph
end TetraStereo.Engine.RingSaddle.Passage
end
