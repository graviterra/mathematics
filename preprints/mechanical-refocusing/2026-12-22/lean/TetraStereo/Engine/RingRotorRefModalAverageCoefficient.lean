import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageReflection

/-! # From Taylor series to a modal polynomial for the radial leading term -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

namespace Average
open MvPolynomial Radial
variable {κ : Type} {p : MvPolynomial κ ℝ} {C : κ → ℝ → ℝ}
variable {F : X → X} {A : X →L[ℝ] X} {D : ℝ → X → X} {m : ℕ}
    {y v q b : ℝ → X} {x : X} {hc : Complete F}
open Fourier
variable {G B : X → X} {V : X → ℝ}
variable [Fintype κ] {w : κ → ℝ}

omit [FiniteDimensional ℝ X] in
theorem radial_eval (T : MultilinearMap ℝ (fun _ : Fin m => X) X) (z : κ → X) :
    ∃ p : MvPolynomial κ ℝ, ∀ a, eval a p = ⟪mix z a,T (fun _ => mix z a)⟫_ℝ := by
  refine ⟨∑ r : Fin m → κ, (∏ i, MvPolynomial.X (r i)) *
    ∑ j, MvPolynomial.X j * MvPolynomial.C ⟪z j,T (fun i => z (r i))⟫_ℝ,?_⟩
  intro a
  simp only [map_sum,map_mul,map_prod,eval_X,eval_C]
  have e := T.map_sum (fun _ (i : κ) => a i • z i)
  change _ = ⟪mix z a,T (fun _ => ∑ i, a i • z i)⟫_ℝ
  rw [e,inner_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [T.map_smul_univ (fun i => a (r i)) (fun i => z (r i)),real_inner_smul_right]
  simp only [mix,sum_inner,real_inner_smul_left]

omit [FiniteDimensional ℝ X] in
theorem coefficient (ag : AnalyticOnNhd ℝ G univ)
    (ho : G =O[𝓝 0] fun x => ‖x‖ ^ m) :
    ∃ B, Leading G m B ∧
      ∀ z : κ → X, ∃ p : MvPolynomial κ ℝ, ∀ a, eval a p = ⟪mix z a,B (mix z a)⟫_ℝ := by
  obtain ⟨p,hp⟩ := ag 0 (mem_univ _)
  refine ⟨fun z => p m (fun _ => z),⟨ag,?_,?_,?_⟩,radial_eval (p m).toMultilinearMap⟩
  · intro z _
    exact (p m).analyticAt.comp (show AnalyticAt ℝ (fun z : X => fun _ : Fin m => z) z
      from analyticAt_pi_iff.mpr fun _ => analyticAt_id)
  · intro s z
    simpa using (p m).map_smul_univ (fun _ => s) (fun _ => z)
  · have hs : p.partialSum (m + 1) = fun z => p m (fun _ => z) := by
      funext z
      refine Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m)) ?_
      intro j hj hji
      exact jet_diagonal_zero hp ho j ((Finset.mem_range_succ_iff.mp hj).lt_of_ne hji) z
    simpa only [zero_add,hs] using hp.isBigO_sub_partialSum_pow (m+1)

omit [FiniteDimensional ℝ X] in
theorem flat_zero (ag : AnalyticOnNhd ℝ G univ)
    (ho : ∀ m : ℕ, G =O[𝓝 0] fun x => ‖x‖ ^ (m+1)) : G = 0 := by
  obtain ⟨p,hp⟩ := ag 0 (mem_univ _)
  have hz (m : ℕ) (x : X) := jet_diagonal_zero hp (ho m) m (by omega) x
  obtain ⟨r,hr⟩ := hp
  apply ag.eq_of_eventuallyEq (fun _ _ => analyticAt_const)
  filter_upwards [Metric.eball_mem_nhds (0:X) hr.r_pos] with x hx
  have hs := hr.hasSum hx
  simp only [hz,zero_add] at hs
  exact hs.unique (hasSum_zero)

assert_kernel_only radial_eval
assert_kernel_only coefficient
assert_kernel_only flat_zero
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
