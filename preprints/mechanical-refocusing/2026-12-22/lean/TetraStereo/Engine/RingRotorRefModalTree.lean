import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalProfile
import TetraStereo.Engine.RingRotorRefModalEdge

/-! # A polynomial rank witness for every independent incidence family -/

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

variable {d : Fin (n+1) → σ → ℝ}

omit [Fintype σ] [DecidableEq σ] in
theorem next_column (hd : LinearIndependent ℝ d) (c : Fin n → ℝ) :
    ∑ i, c i • d i.succ ≠ d 0 := by
  intro he
  let a : Fin (n+1) → ℝ := Fin.cons (-1) c
  have hz : ∑ i, a i • d i = 0 := by
    rw [Fin.sum_univ_succ]
    simp [a,he]
  have hk := Fintype.linearIndependent_iff.mp hd a hz 0
  simp [a] at hk

omit [Fintype σ] [DecidableEq σ] in
theorem start_edge (d : Fin (n+1) → σ → ℝ) (w : Fin n → ℝ) :
    stiffness d (Fin.cons 0 w) = stiffness (fun i => d i.succ) w := by
  ext i j
  simp [stiffness,Fin.sum_univ_succ]

theorem extend_full (hd : LinearIndependent ℝ d) (hw : ∀ i, 0 < w i)
    (h : Full (fun i => d i.succ) w) : Full d (Fin.cons 0 w) := by
  let u := fun i : Fin n => d i.succ
  have hu : LinearIndependent ℝ u := hd.comp Fin.succ (Fin.succ_injective _)
  obtain ⟨q,hq,hz,hn⟩ := column_isolation hu hw (next_column hd)
  intro c hc
  simp only [profiles,start_edge] at hc
  have e := polynomial_vanish (d := d) (M := stiffness u w) c hc q hq
  rw [Fin.sum_univ_succ] at e
  have se (i : Fin n) : aeval (stiffness u w) q *ᵥ d i.succ = 0 := hz i
  simp only [se,dotProduct_zero,mul_zero,Finset.sum_const_zero,add_zero] at e
  have hc₀ := (mul_eq_zero.mp e).resolve_right hn
  have hs (p : Fin n) : ∑ i, c i.succ * profiles n u w p i = 0 := by
    have hh := hc p.castSucc
    rw [Fin.sum_univ_succ,hc₀,zero_mul,zero_add] at hh
    exact hh
  exact Fin.cases hc₀ (h (fun i => c i.succ) hs)

/-- With independent edge vectors, the matrix of the first n stiffness
powers is generically invertible. The proof works in the ambient space
and does not require perturbation theory or a simple-spectrum assumption. -/
theorem independent_witness (hu : LinearIndependent ℝ u) :
    ∃ w, (∀ i, 0 < w i) ∧ Full u w := by
  induction n with
  | zero =>
    exact ⟨fun _ => 1,fun _ => zero_lt_one,fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨w,hw,h⟩ := ih (hu.comp Fin.succ (Fin.succ_injective _))
    exact (extend_full hu hw h).positive

theorem independent_generic (hu : LinearIndependent ℝ u) :
    fullCertificate u ≠ 0 ∧ certificate n u ≠ 0 ∧ Dense {w | PairRank (profiles n u w)} := by
  obtain ⟨w,_,h⟩ := independent_witness hu
  have hf := (fullCertificate_iff u w).mpr h
  have he := (certified n u w).mpr (h.pair hu)
  exact ⟨fun eq => hf (by rw [eq,map_zero]),fun eq => he (by rw [eq,map_zero]),
    h.generic.mono (fun _ hz => Full.pair hz hu)⟩

assert_kernel_only next_column
assert_kernel_only start_edge
assert_kernel_only extend_full
assert_kernel_only independent_witness
assert_kernel_only independent_generic
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
