import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWeightBasis
import TetraStereo.Engine.RingRotorRefModalFlow

/-! # Return of the actual linear oscillator components -/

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

theorem oscillator_return {q v : ℝ → ℝ} {m : ℕ} (hh : 0 < h)
    (r : Motion (fun x => -(angular h m)^2*x) q v)
    (hz : m = 0 → v 0 = 0) : q h = q 0 ∧ v h = v 0 := by
  by_cases z : m = 0
  · have t : Motion (fun x => -(angular h m)^2*x) (fun _ => q 0) (fun _ => 0) :=
      ⟨fun t => hasDerivAt_const t _,fun t => by
        simpa [z,angular] using hasDerivAt_const t (0:ℝ)⟩
    obtain ⟨a,b⟩ := r.unique (by fun_prop) t rfl (hz z) h
    exact ⟨a,b.trans (hz z).symm⟩
  let a := angular h m
  have ha : 0 < a := by unfold a angular; positivity
  have d (t : ℝ) : HasDerivAt (fun s => a*s) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  have t : Motion (fun x => -a^2*x)
      (fun s => cos (a*s) * q 0 + sin (a*s) * v 0 / a)
      (fun s => -(sin (a*s) * a) * q 0 + cos (a*s) * v 0) := by
    constructor
    · intro s
      convert ((d s).cos.mul_const (q 0)).add (((d s).sin.mul_const (v 0)).div_const a)
        using 1
      field_simp
    · intro s
      convert (((d s).sin.mul_const a).neg.mul_const (q 0)).add
        ((d s).cos.mul_const (v 0)) using 1
      field_simp
      ring
  have e := r.unique (by fun_prop) t (by simp) (by simp) h
  have eq : a*h = m*(2*π) := div_mul_cancel₀ _ hh.ne'
  have sn : sin (m*(2*π)) = 0 := by simpa using sin_nat_mul_two_pi_sub 0 m
  simpa [eq,sn,cos_nat_mul_two_pi] using e

/-- The mass-normalized linear equation along one spatial axis. -/
def springOp (u : ι → σ → ℝ) (w : ι → ℝ) :
    EuclideanSpace ℝ σ →L[ℝ] EuclideanSpace ℝ σ :=
  -(stiffness u w).toEuclideanLin.toContinuousLinearMap

theorem complete_springOp (u : ι → σ → ℝ) (w : ι → ℝ) : Complete (springOp u w) :=
  complete_linear _

theorem Resonance.component (r : Resonance u w h) (i : σ) (y : EuclideanSpace ℝ σ) :
    ⟪r.b i,springOp u w y⟫_ℝ = -(angular h (r.m i))^2 * ⟪r.b i,y⟫_ℝ := by
  have e : (stiffness u w).toEuclideanLin (r.b i) = (angular h (r.m i))^2 • r.b i :=
    congrArg (WithLp.toLp 2) (r.eigen i)
  change ⟪_, -((stiffness u w).toEuclideanLin y)⟫_ℝ = _
  rw [inner_neg_right,← (isHermitian_iff_isSymmetric.mp (stiffness_selfadjoint u w))
    (r.b i) y,e,real_inner_smul_left,neg_mul]

theorem Resonance.project (r : Resonance u w h) (i : σ)
    {q v : ℝ → EuclideanSpace ℝ σ} (m : Motion (springOp u w) q v) :
    Motion (fun x => -(angular h (r.m i))^2 * x)
      (fun s => ⟪r.b i,q s⟫_ℝ) (fun s => ⟪r.b i,v s⟫_ℝ) := by
  refine ⟨fun t => (innerSL ℝ (r.b i)).hasFDerivAt.comp_hasDerivAt t (m.position t),?_⟩
  intro t
  rw [← r.component]
  exact (innerSL ℝ (r.b i)).hasFDerivAt.comp_hasDerivAt t (m.velocity t)

assert_kernel_only oscillator_return
assert_kernel_only complete_springOp
assert_kernel_only Resonance.component
assert_kernel_only Resonance.project
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
