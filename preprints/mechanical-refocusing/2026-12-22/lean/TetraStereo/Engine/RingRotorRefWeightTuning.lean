import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWeightLattice
import TetraStereo.Engine.RingRotorRefRigidityNewton

/-! # Exact realization of simple rational internal frequencies -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Matrix
open scoped Topology

variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {n k : ℕ} {u : ι → σ → ℝ} {w : ι → ℝ} {a : Fin n → ι}

/-- With one known zero root the first card(σ)−1 power sums
identify any simple target spectrum, up to permutation. -/
theorem permutation_of_spectralData {x y : σ → ℝ}
    (hx : ∃ i, x i = 0) (hy : ∃ i, y i = 0) (hs : Function.Injective x)
    (he : spectralData (Fintype.card σ - 1) x = spectralData (Fintype.card σ - 1) y) :
    ∃ e : Equiv.Perm σ, ∀ i, x i = y (e i) := by
  have eq (p : Fin (Fintype.card σ - 1)) :
      ∑ i, x i ^ (p.val+1) = ∑ i, y i ^ (p.val+1) :=
    (div_left_inj' (by positivity : ((p.val+1:ℕ) : ℝ) ≠ 0)).mp (congrFun he p)
  choose f hf using Antipodal.power_unique x y hx hy eq
  have inj : Function.Injective f := fun i j h =>
    hs ((hf i).trans ((congrArg y h).trans (hf j).symm))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

/-- Choose simple rational frequencies without changing the graph or masses. -/
theorem tuned [DecidableEq ι] {a : Fin (Fintype.card σ - 1) → ι} {x : σ → ℝ}
    (hx : x ≠ 0) (ht : ∀ e, u e ⬝ᵥ x = 0) (ha : LinearIndependent ℝ (u ∘ a))
    (hp : certificate k u ≠ 0) :
    ∃ (w : ι → ℝ) (d : ℕ) (m : σ → ℕ), (∀ i, 0 < w i) ∧
      PairRank (profiles k u w) ∧ 0 < d ∧ Function.Injective m ∧
      (∃ i, m i = 0) ∧ spectrumOf u w = squares d m := by
  obtain ⟨w,hw,h⟩ := realizable ha hp
  obtain ⟨z,hz⟩ := spectrumOf_zero hx ht w
  rw [traceData_eq] at h
  have l := lattice_limit (spectrumOf_nonnegative hw) hz
  obtain ⟨N,hN,v,hv,hr,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((spectralData_continuous.tendsto _).comp l).eventually h)).exists
  let d := (Fintype.card σ + 1)*N
  let m := lattice z (spectrumOf u w) N
  have hd : 0 < d := by unfold d; positivity
  have hm : Function.Injective m := lattice_injective _ _ _
  have mz : m z = 0 := by simp [m,lattice]
  rw [traceData_eq] at he
  obtain ⟨e,eq⟩ := permutation_of_spectralData
    (show ∃ i, squares (d:ℝ) m i = 0 from ⟨z,by simp [squares,mz]⟩)
    (spectrumOf_zero hx ht v) (squares_injective (by positivity) hm) he.symm
  refine ⟨v,d,m ∘ e.symm,hv,hr,hd,hm.comp e.symm.injective,⟨e z,by simp [mz]⟩,?_⟩
  funext i
  simpa only [e.apply_symm_apply] using (eq (e.symm i)).symm

assert_kernel_only permutation_of_spectralData
assert_kernel_only tuned
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
