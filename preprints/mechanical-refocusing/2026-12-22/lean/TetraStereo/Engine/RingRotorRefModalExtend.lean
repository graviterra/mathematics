import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalMatching

/-! # Iteration of the graph certificate at successive vertices -/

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

variable {κ : Type} {d : Fin n → ι → ℝ} {z x : Fin n → ι → ℝ} {μ : Fin n → ℝ}
    {c : ι → ℝ}
open Matrix
variable {R S : Type} [CommRing R] [CommRing S]
    {σ : Type} [Fintype σ] [DecidableEq σ] {u : ι → σ → ℝ} {w : ι → ℝ}
    {b : Fin n → σ → ℝ}
variable {a : Fin n → ι}

variable {v : κ → σ → ℝ}

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
theorem basis_sum (u : ι → σ → ℝ) (a : Fin n → ι) (c : Fin n → ℝ) :
    basisMatrix u a *ᵥ c = ∑ i, c i • u (a i) := by
  rw [basisMatrix,mulVec_transpose,vecMul_eq_sum]
  rfl

def nextBasis (a : Fin n → ι) (i : κ) : Fin (n+1) → ι ⊕ κ :=
  Fin.cons (Sum.inr i) (fun j => Sum.inl (a j))

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
theorem next_sum (u : ι → σ → ℝ) (a : Fin n → ι) (v : κ → σ → ℝ) (i : κ)
    (c : Fin (n+1) → ℝ) :
    basisMatrix (Sum.elim u v) (nextBasis a i) *ᵥ c =
      c 0 • v i + basisMatrix u a *ᵥ (fun j => c j.succ) := by
  rw [basis_sum,Fin.sum_univ_succ,basis_sum]
  simp [nextBasis]

omit [Fintype ι] [Fintype σ] [DecidableEq σ] in
/-- A new star adds one independent direction when all its edge
differences are in the old span. Select any one of its edges. -/
theorem Covers.grow (s : Covers u a) (i : κ)
    (hx : ∀ c, basisMatrix u a *ᵥ c ≠ v i)
    (hd : ∀ j, ∃ c, basisMatrix u a *ᵥ c = v j - v i) :
    Covers (Sum.elim u v) (nextBasis a i) := by
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have hz : basisMatrix (Sum.elim u v) (nextBasis a i) *ᵥ c = 0 :=
      (basis_sum _ _ _).trans hc
    rw [next_sum] at hz
    have h₀ : c 0 = 0 := by
      by_contra ne
      apply hx ((c 0)⁻¹ • -(fun j : Fin n => c j.succ))
      rw [mulVec_smul,mulVec_neg,← eq_neg_of_add_eq_zero_left hz,inv_smul_smul₀ ne]
    rw [h₀,zero_smul,zero_add,basis_sum] at hz
    exact Fin.cases h₀ (Fintype.linearIndependent_iff.mp s.free (fun j => c j.succ) hz)
  rintro (j|j)
  · obtain ⟨c,hc⟩ := s.spans j
    refine ⟨Fin.cons 0 c,?_⟩
    simp [next_sum,hc]
  · obtain ⟨c,hc⟩ := hd j
    refine ⟨Fin.cons 1 c,?_⟩
    simp [next_sum,hc]

theorem certificate_positive [DecidableEq ι] (h : certificate n u ≠ 0) :
    Dense {w | PairRank (profiles n u w)} ∧
      ∃ w, (∀ i, 0 < w i) ∧ PairRank (profiles n u w) := by
  have hd : Dense {w | PairRank (profiles n u w)} := by
    simpa only [certified] using generic_poly h
  have op : IsOpen (⋂ i, {x : ι → ℝ | 0 < x i}) :=
    isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  obtain ⟨w,hw,he⟩ := hd.inter_open_nonempty _ op
    ⟨fun _ => 1,mem_iInter.mpr fun _ => (show (0:ℝ) < 1 by exact zero_lt_one)⟩
  exact ⟨hd,w,mem_iInter.mp hw,he⟩

assert_kernel_only basis_sum
assert_kernel_only next_sum
assert_kernel_only Covers.grow
assert_kernel_only certificate_positive
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
