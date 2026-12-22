import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWeightScale

/-! # An orthonormal system with simple resonant modes and full internal rank -/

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
variable {h : ℝ}

theorem interior_rank (hw : ∀ i, 0 < w i) (hr : PairRank (profiles k u w))
    (b : OrthonormalBasis σ ℝ (EuclideanSpace ℝ σ)) (m : σ → ℕ) (z : σ)
    (hz : m z = 0)
    (he : ∀ i, stiffness u w *ᵥ ⇑(b i) = (angular h (m i))^2 • ⇑(b i)) :
    FourthRank (fun i : {i // i ≠ z} => fun e => u e ⬝ᵥ ⇑(b i)) := by
  let f := (Fintype.equivFin σ).symm
  have q : Modes u w (fun i => ⇑(b (f i))) (fun i => (angular h (m (f i)))^2) := by
    refine ⟨fun i => he (f i),fun e => ?_⟩
    exact (basis_expansion b (u e)).trans (f.sum_comp (fun i =>
      (u e ⬝ᵥ ⇑(b i)) • ⇑(b i))).symm
  have t : ∀ e, u e ⬝ᵥ ⇑(b z) = 0 :=
    kernel_positive hw _ (by simp [he,hz,angular])
  intro c hc
  apply q.fourth hr c
  intro i j
  simp only [coordinates]
  by_cases hi : f i = z
  · simp [hi,t]
  by_cases hj : f j = z
  · simp [hj,t]
  exact hc ⟨_,hi⟩ ⟨_,hj⟩

theorem resonant [DecidableEq ι] {a : Fin (Fintype.card σ - 1) → ι} {x : σ → ℝ}
    (hx : x ≠ 0) (ht : ∀ e, u e ⬝ᵥ x = 0) (ha : LinearIndependent ℝ (u ∘ a))
    (hp : certificate k u ≠ 0) (hh : 0 < h) :
    ∃ w, (∀ i, 0 < w i) ∧ PairRank (profiles k u w) ∧ Nonempty (Resonance u w h) := by
  obtain ⟨w,d,m,hw,hr,hd,hm,⟨z,hz⟩,hs⟩ := tuned hx ht ha hp
  let r := (2 * π * d / h)^2
  have rp : 0 < r := by unfold r; positivity
  have rwpos : ∀ i, 0 < (r • w) i := fun i => mul_pos rp (hw i)
  have rank := hr.scale rp.ne'
  let B := (stiffness_selfadjoint u w).eigenvectorBasis
  have e (i : σ) : stiffness u (r • w) *ᵥ ⇑(B i) = (angular h (m i))^2 • ⇑(B i) := by
    have ei : stiffness u w *ᵥ ⇑(B i) = spectrumOf u w i • ⇑(B i) :=
      (stiffness_selfadjoint _ _).mulVec_eigenvectorBasis i
    rw [stiffness_scale,smul_mulVec,ei,hs,smul_smul]
    congr 1
    unfold r squares angular
    field_simp
  exact ⟨r • w,rwpos,rank,⟨B,m,z,hm,hz,e,interior_rank rwpos rank B m z hz e⟩⟩

assert_kernel_only interior_rank
assert_kernel_only resonant
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
