import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalTree

/-! # An algebraic certificate for positive-mass trees in leaf order -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Matrix Polynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {u : Fin n → σ → ℝ} {w : Fin n → ℝ}
    {M : Matrix σ σ ℝ} {U : Matrix σ (Fin n) ℝ} {V : Matrix (Fin n) σ ℝ}
    {x : σ → ℝ}

/-- Each edge is oriented from a leaf of the remaining forest at its step.
No restrictions are imposed on earlier incidences of that leaf. -/
structure LeafOrder (a b : Fin n → σ) : Prop where
  distinct : ∀ i, a i ≠ b i
  absent : ∀ i j, i < j → a i ≠ a j ∧ a i ≠ b j

def incidence (a b : Fin n → σ) (m : σ → ℝ) (i : Fin n) (x : σ) : ℝ :=
  (if x = a i then (Real.sqrt (m x))⁻¹ else 0) -
  (if x = b i then (Real.sqrt (m x))⁻¹ else 0)

variable {a b : Fin n → σ} {m : σ → ℝ}

omit [Fintype σ] in
theorem LeafOrder.independent (h : LeafOrder a b) (hm : ∀ x, 0 < m x) :
    LinearIndependent ℝ (incidence a b m) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  by_contra! ne
  let A := Finset.univ.filter fun i => c i ≠ 0
  have hn : A.Nonempty := by
    obtain ⟨i,hi⟩ := ne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := A.min' hn
  have hm' : j ∈ A := Finset.min'_mem _ _
  have hj := (Finset.mem_filter.mp hm').2
  have he := congrFun hc (a j)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at he
  · simp only [incidence,if_true,if_neg (h.distinct j),sub_zero] at he
    exact mul_ne_zero hj (inv_ne_zero (Real.sqrt_pos.mpr (hm _)).ne') he
  intro i hi hne
  by_cases hz : c i = 0
  · rw [hz,zero_mul]
  have hl : j < i :=
    lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hi,hz⟩)) hne.symm
  obtain ⟨h₁,h₂⟩ := h.absent j i hl
  simp [incidence,h₁,h₂]

theorem LeafOrder.generic (h : LeafOrder a b) (hm : ∀ x, 0 < m x) :
    certificate n (incidence a b m) ≠ 0 ∧
      Dense {w | PairRank (profiles n (incidence a b m) w)} :=
  (independent_generic (h.independent hm)).2

theorem LeafOrder.positive (h : LeafOrder a b) (hm : ∀ x, 0 < m x) :
    ∃ w, (∀ i, 0 < w i) ∧ MvPolynomial.eval w (certificate n (incidence a b m)) ≠ 0 := by
  obtain ⟨w,hw,hr⟩ := independent_witness (h.independent hm)
  exact ⟨w,hw,(certified _ _ _).mpr (hr.pair (h.independent hm))⟩

assert_kernel_only LeafOrder.independent
assert_kernel_only LeafOrder.generic
assert_kernel_only LeafOrder.positive
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
