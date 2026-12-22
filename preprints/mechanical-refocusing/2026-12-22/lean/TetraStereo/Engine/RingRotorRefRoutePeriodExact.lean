import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRoutePeriodFlow

/-! # Exact positive antipodal times from a single antipodal sample -/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Period
open Real Function

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [Nontrivial X] {F : X → X} {ν τ : ℝ}

/-- The antipodal time set of the nonlinear flow equals that of its
isotropic linearization as soon as it has a positive member. -/
theorem antipodal_iff (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (he : hc.atTime τ = fun z => -z) (ht : 0 < τ) (hν : 0 < ν)
    (hl : ∀ x, fderiv ℝ F 0 x = (-(ν^2)) • x) {t : ℝ} (hp : 0 < t) :
    (hc.atTime t = fun z => -z) ↔ ∃ n : ℕ, Odd n ∧ ν*t = n*π := by
  refine ⟨fun e => (minimal_step hc hf e hp hν hl).1,?_⟩
  rintro ⟨n,⟨j,rfl⟩,eq⟩
  obtain ⟨_,h₂,h₁⟩ := minimal_step hc hf he ht hν hl
  have t' : t = ((2*j+1:ℕ):ℝ)*(π/ν) := by
    rw [← mul_div_assoc,eq_div_iff hν.ne',mul_comm t,eq]
  have sq : (hc.atTime (π/ν))^[2] = id := by
    rw [hc.at_nat hf,Nat.cast_ofNat,h₂]
  rw [t',← hc.at_nat hf,← Nat.succ_eq_add_one,iterate_succ,iterate_mul,sq]
  simpa using h₁

assert_kernel_only antipodal_iff

end TetraStereo.Engine.RingSaddle.Passage.Period
end
