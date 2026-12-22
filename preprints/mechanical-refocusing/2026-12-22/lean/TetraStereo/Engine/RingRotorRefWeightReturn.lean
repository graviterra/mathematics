import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWeightPhase

/-! # Complete linear return at a prescribed time -/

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
open scoped InnerProductSpace
variable {h : ℝ}

/-- Every launch with zero translational velocity returns in both variables.
Completeness is included to rule out a vacuous return statement. -/
def LinearReturn (u : ι → σ → ℝ) (w : ι → ℝ) (x : σ → ℝ) (h : ℝ) : Prop :=
  Complete (springOp u w) ∧
    ∀ q v, Motion (springOp u w) q v → x ⬝ᵥ ⇑(v 0) = 0 → q h = q 0 ∧ v h = v 0

theorem Resonance.zero_mode (r : Resonance u w h) (hh : 0 < h)
    {x : σ → ℝ} (ht : ∀ e, u e ⬝ᵥ x = 0) :
    WithLp.toLp 2 x = ⟪r.b r.z,WithLp.toLp 2 x⟫_ℝ • r.b r.z := by
  let y : EuclideanSpace ℝ σ := WithLp.toLp 2 x
  have h0 : springOp u w y = 0 := by
    change -((stiffness u w).toEuclideanLin y) = 0
    simp [y,stiffness_apply,ht]
  refine (r.b.sum_repr' y).symm.trans (Fintype.sum_eq_single r.z ?_)
  intro i hi
  have hn : r.m i ≠ 0 := fun e => hi (r.simple (e.trans r.translation.symm))
  have ha : 0 < angular h (r.m i) := by unfold angular; positivity
  have he := r.component i y
  rw [h0,inner_zero_right] at he
  rw [(mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 ha.ne')),
    zero_smul]

theorem Resonance.linearReturn (r : Resonance u w h) (hh : 0 < h)
    {x : σ → ℝ} (hx : x ≠ 0) (ht : ∀ e, u e ⬝ᵥ x = 0) :
    LinearReturn u w x h := by
  refine ⟨complete_springOp u w,?_⟩
  intro q v m hv
  have h0 : ⟪WithLp.toLp 2 x,v 0⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
    exact hv
  have e := r.zero_mode hh ht
  have nz : ⟪r.b r.z,WithLp.toLp 2 x⟫_ℝ ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at e
    exact hx (congrArg WithLp.ofLp e)
  rw [e,real_inner_smul_left] at h0
  have he (i : σ) : ⟪r.b i,q h⟫_ℝ = ⟪r.b i,q 0⟫_ℝ ∧
      ⟪r.b i,v h⟫_ℝ = ⟪r.b i,v 0⟫_ℝ := by
    apply oscillator_return hh (r.project i m)
    intro hi
    rw [r.simple (hi.trans r.translation.symm)]
    exact (mul_eq_zero.mp h0).resolve_left nz
  have ext (a b : EuclideanSpace ℝ σ) (h : ∀ i, ⟪r.b i,a⟫_ℝ = ⟪r.b i,b⟫_ℝ) : a = b :=
    (r.b.sum_repr' a).symm.trans ((Finset.sum_congr rfl (fun i _ =>
      congrArg (· • r.b i) (h i))).trans (r.b.sum_repr' b))
  exact ⟨ext _ _ fun i => (he i).1,ext _ _ fun i => (he i).2⟩

/-- Prescribed complete return, with positive spring weights, simple internal
frequencies and the full fourth-power rank on the very same modes. -/
theorem prescribed [DecidableEq ι] {a : Fin (Fintype.card σ - 1) → ι} {x : σ → ℝ}
    (hx : x ≠ 0) (ht : ∀ e, u e ⬝ᵥ x = 0) (ha : LinearIndependent ℝ (u ∘ a))
    (hp : certificate k u ≠ 0) (hh : 0 < h) :
    ∃ w, (∀ i, 0 < w i) ∧ PairRank (profiles k u w) ∧
      Nonempty (Resonance u w h) ∧ LinearReturn u w x h := by
  obtain ⟨w,hw,hr,⟨r⟩⟩ := resonant hx ht ha hp hh
  exact ⟨w,hw,hr,⟨r⟩,r.linearReturn hh hx ht⟩

assert_kernel_only Resonance.zero_mode
assert_kernel_only Resonance.linearReturn
assert_kernel_only prescribed
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
