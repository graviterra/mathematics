import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefLowerPrimes

/-!
# A harmonic force with no common returning kick

The harmonic background is an actual member of the mixed class with
empty positive-rest family. The oscillator formula applies to every
Newton motion, including the response used to define the quiet subspace.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus.Isolation

open Set Census
open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n : ℕ}
  (E : OrthonormalBasis (Fin n) ℝ X) (k : Fin n → ℝ)

def force : X →L[ℝ] X :=
  ∑ i, ((-(k i ^ 2)) • (innerSL ℝ (E i))).smulRight (E i)

theorem project (i : Fin n) (x : X) :
    ⟪E i,force E k x⟫_ℝ = -(k i ^ 2) * ⟪E i,x⟫_ℝ := by
  rw [force,ContinuousLinearMap.sum_apply,inner_sum,Finset.sum_eq_single i]
  · change ⟪E i,(-(k i ^ 2) * ⟪E i,x⟫_ℝ) • E i⟫_ℝ = _
    rw [real_inner_smul_right,E.inner_eq_one,mul_one]
  · intro j _ hji
    change ⟪E i,(-(k j ^ 2) * ⟪E j,x⟫_ℝ) • E j⟫_ℝ = _
    rw [real_inner_smul_right,E.inner_eq_zero hji.symm,mul_zero]
  · simp

theorem symmetric : (force E k).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪force E k x,y⟫_ℝ = ⟪x,force E k y⟫_ℝ
  rw [← E.sum_inner_mul_inner,← E.sum_inner_mul_inner x]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (E i) (force E k x),real_inner_comm (E i) x,project,project]
  ring

theorem analytic : AnalyticOnNhd ℝ (force E k) univ :=
  fun _ _ => (force E k).analyticAt _

theorem harmonic_split [FiniteDimensional ℝ X] :
    Split (force E k) (quadratic (force E k)) (force E k) 0 := by
  have hm := mixed_split (∅ : Finset Empty)
    (fun i => (i.elim : Bond X ℝ)) (force E k) (symmetric E k)
  unfold mixed energy detector at hm
  simpa using hm

variable {E k} {t : Fin n → ℝ} {q v : ℝ → X}

/-- The scalar initial value problem on each coordinate determines its endpoint. -/
theorem coordinate (m : Motion (force E k) q v) (i : Fin n) (hk : k i ≠ 0) (u : ℝ) :
    ⟪E i,q u⟫_ℝ = Spring.position (k i) ⟪E i,q 0⟫_ℝ ⟪E i,v 0⟫_ℝ u := by
  have mm : Motion (Spring.force (k i)) (fun s => ⟪E i,q s⟫_ℝ)
      (fun s => ⟪E i,v s⟫_ℝ) := project_motion m (project E k i)
  exact (mm.unique (Spring.smooth (k i))
    (Spring.motion hk ⟪E i,q 0⟫_ℝ ⟪E i,v 0⟫_ℝ)
    (by simp [Spring.position]) (by simp [Spring.velocity]) u).1

theorem Isolates.fixed (r : Isolates k t) (m : Motion (force E k) q v)
    {i j : Fin n} (hij : i ≠ j) : ⟪E j,q (t i) - q 0⟫_ℝ = 0 := by
  have hs := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl (r.returns i j hij))
  rw [inner_sub_right,coordinate m j (r.frequency j).ne',Spring.position,
    r.returns i j hij,hs,mul_one,mul_zero,add_zero,sub_self]

theorem Isolates.missed_eq [FiniteDimensional ℝ X] (r : Isolates k t)
    (E : OrthonormalBasis (Fin n) ℝ X) : missed (force E k) (range t) = {0} := by
  rw [(harmonic_split E k).missed_eq]
  ext d
  constructor
  · rintro ⟨q,v,hq,hv,m,h⟩
    have hz (i : Fin n) : ⟪E i,d⟫_ℝ = 0 := by
      have he := (h (t i) (subset_closure (mem_range_self i))).1
      rw [abs_of_pos (r.lag i)] at he
      have hp := coordinate m i (r.frequency i).ne' (t i)
      rw [he,hq,hv,inner_zero_right,Spring.position,zero_mul,zero_add] at hp
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hp.symm).resolve_right
        (r.active i))).resolve_right (r.frequency i).ne'
    change d = 0
    rw [← E.sum_repr' d]
    simp [hz]
  · rintro rfl
    exact Submodule.zero_mem _

assert_kernel_only project
assert_kernel_only symmetric
assert_kernel_only analytic
assert_kernel_only harmonic_split
assert_kernel_only coordinate
assert_kernel_only Isolates.fixed
assert_kernel_only Isolates.missed_eq

end TetraStereo.Engine.RingSaddle.Passage.Refocus.Isolation
end
