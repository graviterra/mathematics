import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphCriterion

/-! # The corrected spring is positive semidefinite on the full space -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
variable {p : ι → Stretch} {Ω : Type}
variable {C : ι → Y →L[ℝ] Y}

namespace Graph

omit [FiniteDimensional ℝ X] in
theorem off_resonance (hs : P.toLinearMap.IsSymmetric)
    {d : X} {a : ℝ} (ha : 0 < a) (he : P d = a • d) :
    resonantSpace P T L ≤ LinearMap.ker (innerSL ℝ d).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro u ⟨k,hk⟩
  change ⟪d,u⟫_ℝ = 0
  by_contra hn
  have e : ⟪P d,u⟫_ℝ = ⟪d,P u⟫_ℝ := hs d u
  rw [he,hk.mode,real_inner_smul_left,real_inner_smul_right] at e
  nlinarith [mul_right_cancel₀ hn e]

theorem extend_sign (r : Split F U A T) (s : Split G V P T)
    (hl : h ∈ L) (hn : h ≠ 0) (ho : observation F L = observation G L)
    (hu : ∀ x, ⟪x,A x⟫_ℝ ≤ 0)
    (hq : ∀ x, A x - P x ∈ quiet A T L) (x : X) :
    ⟪x,P x⟫_ℝ ≤ 0 := by
  have hm := ((r.spaces_iff s (subset_closure hl) hn).mp ho).1
  let B := s.symm.eigenvectorBasis rfl
  rw [← B.sum_inner_mul_inner]
  refine Finset.sum_nonpos fun i _ => ?_
  let a := s.symm.eigenvalues rfl i
  have e : P (B i) = a • B i := s.symm.apply_eigenvectorBasis rfl i
  have ha : a ≤ 0 := by
    by_contra! hp
    have q := hq (B i)
    rw [quiet_eq_span r.symm hl hn] at q
    have he : ⟪B i,A (B i) - P (B i)⟫_ℝ = 0 := off_resonance s.symm hp e (hm.le q)
    rw [inner_sub_right,e,real_inner_smul_right,B.inner_eq_one,mul_one] at he
    linarith [hu (B i)]
  have eq : ⟪B i,P x⟫_ℝ = ⟪P (B i),x⟫_ℝ := (s.symm _ _).symm
  rw [eq,e,real_inner_smul_left,real_inner_comm x]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg ⟪x,B i⟫_ℝ)]

theorem base_sign (x : X) : ⟪x,Stretch.stiffness J p x⟫_ℝ ≤ 0 := by
  simp only [Stretch.stiffness,linearBonds_apply,assembled,inner_sum,
    ContinuousLinearMap.adjoint_inner_right,real_inner_smul_right]
  exact Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (p i).hk.le) real_inner_self_nonneg

theorem sign (hl : h ∈ L) (hn : h ≠ 0)
    (hc : ∀ i, (C i).toLinearMap.IsSymmetric)
    (hq : ∀ x, load J C x ∈ quiet (Stretch.stiffness J p) (Stretch.test J p) L)
    (spec : Allowed (Stretch.stiffness J p) (Stretch.test J p) L
      (Stretch.stiffness J p + -load J C) (spectrum L)) (x : X) :
    ⟪x,(Stretch.stiffness J p + -load J C) x⟫_ℝ ≤ 0 := by
  have r := Stretch.split J p
  have s := add_split r (negative (J := J) hc)
  have op := sufficient r s hl hn spec (fun x => by simpa using hq x)
  exact extend_sign r s hl hn op base_sign (fun x => by simpa using hq x) x

assert_kernel_only off_resonance
assert_kernel_only extend_sign
assert_kernel_only base_sign
assert_kernel_only sign
end Graph
end TetraStereo.Engine.RingSaddle.Passage
end
