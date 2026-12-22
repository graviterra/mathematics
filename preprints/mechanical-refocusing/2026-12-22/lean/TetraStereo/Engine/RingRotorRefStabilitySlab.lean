import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityRest

/-! # Closed endpoint constraints and strict-cost witnesses on a harmonic axis -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Real Census

variable {F G : X → X} {d : X} {k j : ℝ}

omit [FiniteDimensional ℝ X] in
theorem axial_bound (r : Axis F d k) (h : ℝ) : observation F {h} ⊆
    {p : Ticket X | (k * (⟪d,p.2.1⟫_ℝ - ⟪d,p.1⟫_ℝ * cos (k*h))) ^ 2 ≤
      2*p.2.2 * (sin (k*h))^2} := by
  apply closure_minimal _ (isClosed_le (by fun_prop) (by fun_prop))
  rintro ⟨x,y,b⟩ ⟨_,⟨q,v,t,m,(ht : t = h),rfl,rfl,rfl⟩,hb⟩
  subst t
  change (k * (⟪d,q h⟫_ℝ - ⟪d,q 0⟫_ℝ * cos (k*h))) ^ 2 ≤ 2*b * (sin (k*h))^2
  change ‖v 0‖^2 / 2 < b at hb
  have e : k * (⟪d,q h⟫_ℝ - ⟪d,q 0⟫_ℝ * cos (k*h)) = ⟪d,v 0⟫_ℝ * sin (k*h) := by
    rw [scalar r m,Spring.position]
    have pk := r.positive
    field_simp
    ring
  rw [e,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have l := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm d (v 0)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,r.unit,one_mul] at l
  exact l.trans (by linarith)

omit [FiniteDimensional ℝ X] in
theorem axial_launch (r : Axis F d k) (c : Complete F) (h : ℝ) {B : ℝ} (hp : 0 < B) :
    ∃ y : X, ((0:X),y,B) ∈ observation F {h} ∧
      ⟪d,y⟫_ℝ = Real.sqrt B / k * sin (k*h) := by
  let v := Real.sqrt B • d
  have hv : kinetic v < B := by
    unfold kinetic
    simp only [v,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt hp.le,
      ← real_inner_self_eq_norm_sq,r.unit, mul_one]
    linarith
  refine ⟨_,cloud.contains c (subset_closure (mem_singleton h)) hv,?_⟩
  have nd : ‖d‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq d).symm.trans r.unit
  simpa [Complete.atTime,Complete.start,Spring.position,v,real_inner_smul_right,nd]
    using scalar r (c.run (0,v)) h

assert_kernel_only axial_bound
assert_kernel_only axial_launch
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
