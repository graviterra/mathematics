import TetraStereo.KernelOnly
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith

/-! # Finite order rigidity of a smooth return map

An invariant orbit average detects equality with the identity near a fixed point
with trivial derivative. Only local injectivity is needed, so the real normed
space need not be complete or finite-dimensional. -/

set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Period
open Filter Set Function
open scoped Topology NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → X} {n : ℕ} {x : X}

def average (f : X → X) (n : ℕ) (y : X) : X :=
  (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, f^[i] y

theorem shift (h : f^[n] = id) (y : X) :
    average f n (f y) = average f n y := by
  unfold average
  congr 1
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  have e := Finset.sum_range_sub (fun i => f^[i] y) n
  simpa only [iterate_succ_apply, h, iterate_zero_apply, id_eq, sub_self] using e

theorem strict (hn : 0 < n) (hx : f x = x) (hd : HasStrictFDerivAt f (1 : X →L[ℝ] X) x) :
    HasStrictFDerivAt (average f n) (1 : X →L[ℝ] X) x := by
  have d : HasStrictFDerivAt (fun y => ∑ i ∈ Finset.range n, f^[i] y)
      (∑ _i ∈ Finset.range n, (1 : X →L[ℝ] X)) x :=
    HasStrictFDerivAt.fun_sum (A := fun i => f^[i]) fun i _ => by
      simpa only [one_pow] using hd.iterate hx i
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at d
  have e := d.const_smul (n:ℝ)⁻¹
  rw [inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)] at e
  exact e

theorem local_identity (hn : 0 < n) (h : f^[n] = id) (hx : f x = x)
    (hd : HasStrictFDerivAt f (1 : X →L[ℝ] X) x) : f =ᶠ[𝓝 x] id := by
  obtain ⟨s, hs, ht⟩ := (strict hn hx hd).approximates_deriv_on_nhds
    (c := (1:ℝ≥0)/2) (Or.inr (by norm_num))
  have hf : Tendsto f (𝓝 x) (𝓝 x) := by simpa only [hx] using hd.continuousAt.tendsto
  filter_upwards [hs,hf hs] with y hy hfy
  have e := ht (f y) hfy y hy
  simp only [shift h,sub_self,zero_sub,ContinuousLinearMap.one_apply,norm_neg,
    NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at e
  change f y = y
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (f y-y)]))

/-- A finite-order C¹ map with identity derivative at one fixed point is trivial. -/
theorem rigidity (hf : ContDiff ℝ 1 f) (hn : 0 < n) (h : f^[n] = id) (hx : f x = x)
    (hd : fderiv ℝ f x = 1) : f = id := by
  let S := {y | f y = y ∧ fderiv ℝ f y = 1}
  have hc : IsClosed S :=
    (isClosed_eq hf.continuous continuous_id).inter
      (isClosed_eq (hf.continuous_fderiv one_ne_zero) continuous_const)
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,dy⟩
    have d := hf.hasStrictFDerivAt (x := y) one_ne_zero
    rw [dy] at d
    have e := local_identity hn h hy d
    filter_upwards [e,e.fderiv (𝕜 := ℝ)] with z hz dz
    exact ⟨hz,dz.trans (hasFDerivAt_id z).fderiv⟩
  have hu : S = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨x,hx,hd⟩
  funext y
  exact (show y ∈ S by rw [hu]; trivial).1

/-- If an odd iterate is a reflection and the square has trivial derivative
at a fixed point, then the original return is that same reflection. -/
theorem odd_reduction (hn : Odd n) (h : f^[n] = fun y => -y)
    (hf : ContDiff ℝ 1 f^[2]) (hx : f^[2] x = x)
    (hd : fderiv ℝ f^[2] x = 1) : f^[2] = id ∧ f = fun y => -y := by
  have e : f^[2]^[n] = id := by
    rw [← iterate_mul,mul_comm,iterate_mul,h]
    funext y
    simp [iterate_succ_apply]
  obtain ⟨j,rfl⟩ := hn
  have h₂ := rigidity hf (by omega) e hx hd
  rw [← Nat.succ_eq_add_one,iterate_succ,iterate_mul,h₂] at h
  exact ⟨h₂,by simpa using h⟩

assert_kernel_only rigidity
assert_kernel_only odd_reduction

end TetraStereo.Engine.RingSaddle.Passage.Period
end
