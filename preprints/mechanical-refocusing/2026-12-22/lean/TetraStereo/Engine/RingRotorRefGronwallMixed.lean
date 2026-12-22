import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFifthScale
import TetraStereo.Engine.RingRotorRefGronwall

/-!
# Uniform force estimates from the mixed network expansions

The remainders are continuous together in scale and direction.
Compactness of the closed unit ball upgrades the exact identities
along rays to norm estimates near the equilibrium.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Asymptotics Metric Endpoint Refocus
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G : X → X} {n : ℕ}
  {P A T H K : X →L[ℝ] X} {N : ℝ → X → X}

/-- A continuous coefficient on the rescaled rays yields a uniform
bound. Including zero among the directions covers the zero space. -/
theorem isBigO_of_ray_expansion (hc : Continuous (Function.uncurry N))
    (he : ∀ s : ℝ, ∀ y : X, F (s • y) = (s^n) • N s y) :
    F =O[𝓝 0] fun x : X => ‖x‖^n := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℝ × X) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : X) zero_lt_one] with x hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ ≤ 1 := by
    by_cases hz : x = 0 <;> simp [y,hz,norm_smul]
  have heq : ‖x‖ • y = x := by
    by_cases hz : x = 0 <;> simp [y,hz]
  have hb : ‖N ‖x‖ y‖ ≤ C := by
    apply hC (‖x‖,y)
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    rw [mem_closedBall,dist_zero_right] at hx
    exact ⟨by simpa using hx,hy⟩
  have hf := he ‖x‖ y
  rw [heq] at hf
  rw [hf,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem Cubic.sub_isBigO_three (c : Cubic F P A T N) :
    (fun x => F x - P x) =O[𝓝 0] fun x : X => ‖x‖^3 := by
  refine isBigO_of_ray_expansion (N := fun s y => -N s y) c.regular.neg ?_
  intro s y
  rw [c.expands,map_smul,smul_neg]
  abel

variable {ι κ Y Z : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] {e : ι → Bond X Y} {f : κ → Bond X Z}
  {I : Finset ι} {I' : Finset κ}

theorem mixed_sub_isBigO_three (I : Finset ι) (e : ι → Bond X Y) (H : X →L[ℝ] X) :
    (fun x => mixed I e H x - nearMatrix I e H x) =O[𝓝 0] fun x : X => ‖x‖^3 :=
  (mixed_cubic I e H).sub_isBigO_three

theorem Bond.continuous_fifth (b : Bond X Y) :
    Continuous (Function.uncurry b.fifth) := by
  have ha := b.ha
  have hc : Continuous b.r := by unfold Bond.r; fun_prop
  have hp (p : ℝ × X) :
      2*b.a^3*b.r (p.1 • p.2)*(b.r (p.1 • p.2)+b.a)^2 ≠ 0 := by
    have h := b.positive (p.1 • p.2)
    positivity
  unfold Function.uncurry Bond.fifth
  dsimp only
  exact (Continuous.div (by fun_prop) (by fun_prop) hp).smul (by fun_prop)

theorem continuous_quintic (I : Finset ι) (e : ι → Bond X Y) :
    Continuous (Function.uncurry (quintic I e)) :=
  continuous_finset_sum I (fun i _ => (e i).continuous_fifth)

/-- Matching the linear and cubic terms gives fifth order contact even
when the index types and bond target spaces of the networks differ. -/
theorem mixed_sub_isBigO_five (h1 : nearMatrix I e H = nearMatrix I' f K)
    (h3 : ∀ x, cubicPart I e 0 x = cubicPart I' f 0 x) :
    (fun x => mixed I e H x - mixed I' f K x) =O[𝓝 0] fun x : X => ‖x‖^5 := by
  refine isBigO_of_ray_expansion (N := fun s y => quintic I e s y - quintic I' f s y)
    ((continuous_quintic I e).sub (continuous_quintic I' f)) ?_
  intro s y
  rw [(mixed_cubic I e H).expands,(mixed_cubic I' f K).expands,
    fifth_expansion I e,fifth_expansion I' f,h1,h3,show s^5 = s^3*s^2 by ring]
  simp only [smul_sub,smul_smul]
  abel

assert_kernel_only isBigO_of_ray_expansion
assert_kernel_only Cubic.sub_isBigO_three
assert_kernel_only mixed_sub_isBigO_three
assert_kernel_only Bond.continuous_fifth
assert_kernel_only continuous_quintic
assert_kernel_only mixed_sub_isBigO_five

end TetraStereo.Engine.RingSaddle.Passage
end
