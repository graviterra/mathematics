import Mathlib.Analysis.Matrix.Spectrum
import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalPolynomial

/-! # A mode-free certificate including repeated or zero eigenvalues -/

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

omit [Fintype σ] [DecidableEq σ] in
theorem stiffness_selfadjoint (u : ι → σ → ℝ) (w : ι → ℝ) :
    (stiffness u w).IsHermitian := by
  unfold IsHermitian
  ext i j
  simp only [stiffness,conjTranspose_apply,of_apply,star_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem Modes.exists (u : ι → σ → ℝ) (w : ι → ℝ) :
    ∃ (b : Fin (Fintype.card σ) → σ → ℝ) (μ : Fin (Fintype.card σ) → ℝ), Modes u w b μ := by
  have s := stiffness_selfadjoint u w
  let B := s.eigenvectorBasis.reindex (Fintype.equivFin σ)
  refine ⟨fun j => ⇑(B j),fun j => s.eigenvalues ((Fintype.equivFin σ).symm j),?_,?_⟩
  · intro j
    rw [show B j = _ from OrthonormalBasis.reindex_apply _ _ j]
    exact s.mulVec_eigenvectorBasis _
  intro e
  have h := congrArg (WithLp.linearEquiv 2 ℝ (σ → ℝ)) (B.sum_repr' (WithLp.toLp 2 (u e))).symm
  simp only [map_sum,map_smul,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial] at h
  exact h

theorem Modes.profile_expansion (s : Modes u w b μ) (k : ℕ) (p : Fin k) (e : ι) :
    profiles k u w p e = ∑ i, (coordinates u b i e)^2 * μ i ^ (p : ℕ) := by
  have he : stiffness u w ^ (p : ℕ) *ᵥ u e =
      ∑ i, coordinates u b i e • (μ i ^ (p : ℕ) • b i) := by
    refine (congrArg (fun v => stiffness u w ^ (p : ℕ) *ᵥ v) (s.expansion e)).trans ?_
    simp only [mulVec_sum,mulVec_smul,s.power]
  rw [profiles,he,dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coordinates,dotProduct_smul,smul_eq_mul]
  ring

theorem Modes.fourth {k : ℕ} (s : Modes u w b μ) (hp : PairRank (profiles k u w)) :
    FourthRank (coordinates u b) := by
  intro c hc
  have step (x : ι → ℝ) (h : ∀ i, ∑ e, c e * x e * (coordinates u b i e)^2 = 0)
      (p : Fin k) : ∑ e, c e * x e * profiles k u w p e = 0 := by
    simp only [s.profile_expansion,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,h,zero_mul,Finset.sum_const_zero]
  apply hp c
  intro p q
  apply step
  intro j
  simp_rw [mul_right_comm (c _) (profiles _ _ _ _ _)]
  exact step (fun e => (coordinates u b j e)^2) (fun i => hc i j) p

assert_kernel_only stiffness_selfadjoint
assert_kernel_only Modes.exists
assert_kernel_only Modes.profile_expansion
assert_kernel_only Modes.fourth
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
