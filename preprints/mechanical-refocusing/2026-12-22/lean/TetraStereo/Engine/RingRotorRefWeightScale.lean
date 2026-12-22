import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWeightTuning

/-! # Scaling the weights preserves the rank test -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Matrix
open scoped Topology

variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {n k : ℕ} {u : ι → σ → ℝ} {w : ι → ℝ} {a : Fin n → ι}

open Real

def angular (h : ℝ) (m : ℕ) := m * (2 * π) / h

omit [Fintype σ] [DecidableEq σ] in
theorem stiffness_scale (u : ι → σ → ℝ) (w : ι → ℝ) (r : ℝ) :
    stiffness u (r • w) = r • stiffness u w :=
  by ext; simp [stiffness,mul_assoc,Finset.mul_sum]

theorem PairRank.scale (hr : PairRank (profiles k u w)) {r : ℝ} (h : r ≠ 0) :
    PairRank (profiles k u (r • w)) := by
  intro c hc
  apply hr c
  intro i j
  have e := hc i j
  simp only [profiles,stiffness_scale,smul_pow,smul_mulVec,dotProduct_smul,smul_eq_mul] at e
  apply (mul_eq_zero.mp (show (r^i.val * r^j.val) *
      (∑ e, c e * profiles k u w i e * profiles k u w j e) = 0 from ?_)).resolve_left
    (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ h))
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro e _
  unfold profiles
  ring

/-- All modes, with the unique translation distinguished. The integer labels are
distinct. The fourth-power test uses only the internal modes. -/
structure Resonance (u : ι → σ → ℝ) (w : ι → ℝ) (h : ℝ) where
  b : OrthonormalBasis σ ℝ (EuclideanSpace ℝ σ)
  m : σ → ℕ
  z : σ
  simple : Function.Injective m
  translation : m z = 0
  eigen : ∀ i, stiffness u w *ᵥ ⇑(b i) = (angular h (m i))^2 • ⇑(b i)
  fourth : FourthRank (fun i : {i // i ≠ z} => fun e => u e ⬝ᵥ ⇑(b i))

omit [DecidableEq σ] in
theorem basis_expansion (b : OrthonormalBasis σ ℝ (EuclideanSpace ℝ σ)) (x : σ → ℝ) :
    x = ∑ i, (x ⬝ᵥ ⇑(b i)) • ⇑(b i) := by
  have h := congrArg (WithLp.linearEquiv 2 ℝ (σ → ℝ)) (b.sum_repr' (WithLp.toLp 2 x)).symm
  simp only [map_sum,map_smul,EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at h
  exact h

assert_kernel_only stiffness_scale
assert_kernel_only PairRank.scale
assert_kernel_only basis_expansion
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
