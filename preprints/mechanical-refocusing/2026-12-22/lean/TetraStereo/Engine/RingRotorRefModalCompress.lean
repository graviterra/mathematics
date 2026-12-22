import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalSpanning
import TetraStereo.Engine.RingRotorRefModalPhysical

/-! # A common annihilator for an arbitrary old edge space -/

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
variable [Fintype κ] {v : κ → σ → ℝ}

open Polynomial

def basisMatrix (u : ι → σ → ℝ) (a : Fin n → ι) : Matrix σ (Fin n) ℝ :=
  (Matrix.of (u ∘ a))ᵀ

structure Covers (u : ι → σ → ℝ) (a : Fin n → ι) : Prop where
  free : LinearIndependent ℝ (u ∘ a)
  spans : ∀ i, ∃ c, basisMatrix u a *ᵥ c = u i

omit [Fintype σ] [DecidableEq σ] in
theorem Covers.compress (s : Covers u a) (w : ι → ℝ) :
    ∃ V : Matrix (Fin n) σ ℝ, stiffness u w = basisMatrix u a * V := by
  choose c hc using s.spans
  refine ⟨Matrix.of fun j x => ∑ i, c i j * (w i * u i x),?_⟩
  ext x y
  rw [stiffness,of_apply,mul_apply]
  simp only [of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul]
  change _ = (basisMatrix u a *ᵥ c i) x * w i * u i y
  rw [hc]
  ring

omit [DecidableEq σ] in
theorem kernel_positive (hw : ∀ i, 0 < w i) (x : σ → ℝ) (hz : stiffness u w *ᵥ x = 0)
    (i : ι) : u i ⬝ᵥ x = 0 := by
  have he : ∑ i, w i * (u i ⬝ᵥ x)^2 = 0 := by
    refine Eq.trans (b := x ⬝ᵥ (stiffness u w *ᵥ x)) ?_ (by rw [hz,dotProduct_zero])
    rw [stiffness_apply,dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_smul,dotProduct_comm x,smul_eq_mul]
    ring
  have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (hw i).le (sq_nonneg _))).mp he i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_left (hw i).ne')

omit [Fintype ι] [DecidableEq σ] in
theorem Covers.regular (s : Covers u a) (V : Matrix (Fin n) σ ℝ)
    (h : ∀ x, V *ᵥ x = 0 → (basisMatrix u a)ᵀ *ᵥ x = 0) :
    (V * basisMatrix u a).det ≠ 0 := by
  intro hz
  obtain ⟨c,hc,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply independent_gram s.free
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c,hc,?_⟩
  rw [← mulVec_mulVec] at he
  have eq := h _ he
  rw [mulVec_mulVec,basisMatrix,transpose_transpose] at eq
  exact eq

theorem Covers.detector (s : Covers u a) (hw : ∀ i, 0 < w i) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ (∀ i, Polynomial.aeval (stiffness u w) p *ᵥ u i = 0) ∧
      ∀ x, (∀ c, basisMatrix u a *ᵥ c ≠ x) →
        x ⬝ᵥ Polynomial.aeval (stiffness u w) p *ᵥ x ≠ 0 := by
  obtain ⟨V,he⟩ := s.compress w
  have hk (x : σ → ℝ) (hx : V *ᵥ x = 0) : (basisMatrix u a)ᵀ *ᵥ x = 0 := by
    have hz : stiffness u w *ᵥ x = 0 := by rw [he,← mulVec_mulVec,hx,mulVec_zero]
    rw [basisMatrix,transpose_transpose]
    exact funext fun i => kernel_positive hw x hz (a i)
  rw [he]
  refine ⟨(V * basisMatrix u a).charpoly,by simp,?_,fun _ hx => isolate (s.regular V hk) hk hx⟩
  intro i
  obtain ⟨c,hc⟩ := s.spans i
  rw [← hc]
  exact annihilate _ _ _

assert_kernel_only Covers.compress
assert_kernel_only kernel_positive
assert_kernel_only Covers.regular
assert_kernel_only Covers.detector
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
