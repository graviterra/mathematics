import TetraStereo.Engine.RingRotorRefSharpExamples
import TetraStereo.Engine.RingRotorRefStill

/-!
# An additional two-order delay at zero initial velocity
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Filter Asymptotics
open scoped Topology
open Real Refocus MassCycle MassCycle.Square
open scoped InnerProductSpace

namespace Sharp

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {x y p : Positions 4 Y} {i : ZMod 4} {u : ℝ}
    {r : ℕ}
open Half Endpoint

/-- The mean velocity is constant for every launch and every assignment. -/
theorem conserved_mean (c : RingData) (z : Positions 4 Y × Positions 4 Y) (t : ℝ) :
    mean Y (((spec c).atTime t z).2) = mean Y z.2 := by
  have hz (s : ℝ) : HasDerivAt (fun r => mean Y (((spec c).flow z r).2)) 0 s := by
    have h := (mean Y).hasFDerivAt.comp_hasDerivAt s (((spec c).run z).velocity s)
    rw [mean_zero] at h
    exact h
  have e := is_const_of_deriv_eq_zero (fun r => (hz r).differentiableAt)
    (fun r => (hz r).deriv) t 0
  rw [(spec c).start] at e
  exact e

omit [FiniteDimensional ℝ Y] in
private theorem step_twice {z : Positions 4 Y × Positions 4 Y} (hz : mean Y z.2 = 0) :
    step Y (step Y z) = z := by
  have hf (x : Positions 4 Y) : Half.flip Y (Half.flip Y x) = x := by
    apply PiLp.ext
    intro i
    simp only [flip_apply,sub_sub_cancel]
  have hm : mean Y (Half.flip Y z.2) = 0 := by
    rw [← hz]
    apply PiLp.ext
    intro i
    simp only [mean_apply,flip_apply,sub_zero,sub_self,show (1:ZMod 4)-2 = 3 by decide,
      show (1:ZMod 4)-3 = 2 by decide]
    congr 1
    abel
  rw [step_eq z,step_apply,hz,smul_zero,add_zero,hm,smul_zero,add_zero,hf,hf]

private theorem full_linear (c : RingData) :
    (fun z => (spec c).atTime (2*π) z - (step Y).comp (step Y) z)
      =O[𝓝 0] fun z => ‖z‖ ^ 3 := by
  have h := half_linear (Y := Y) c
  have b : (spec (Y := Y) c).atTime π =O[𝓝 0] fun z => ‖z‖ := by
    have hm : (fun z : Positions 4 Y × Positions 4 Y => ‖z‖ ^ 3)
        =O[𝓝 0] fun z => ‖z‖ := by
      simpa only [pow_one] using (jet_norm_pow_mono
        (E := Positions 4 Y × Positions 4 Y) (show 1 ≤ 3 by decide))
    exact ((h.trans hm).add ((step Y).isBigO_id _).norm_right).congr_left fun z =>
      sub_add_cancel _ _
  have a := (h.comp_tendsto (b.trans_tendsto tendsto_norm_zero)).trans (b.norm_left.pow 3)
  have d := ((step Y).isBigO_comp _ _).trans h
  rw [double_phase]
  refine (a.add d).congr_left ?_
  intro z
  simp only [Function.comp_apply,map_sub,ContinuousLinearMap.comp_apply]
  abel

variable {p q : RingData} {n : ℕ}

/-- Reversing the launch after the linear full-period drift negates the
position discrepancy through degree 2n+6. -/
theorem position_reversal (a : Agree n p q) (b : Balanced n p q) :
    (fun z => posMap (spec p) (2*π) (rev (step Y (step Y z))) -
      posMap (spec q) (2*π) (rev (step Y (step Y z))) +
      (posMap (spec p) (2*π) z - posMap (spec q) (2*π) z))
      =O[𝓝 0] fun z => ‖z‖ ^ (2*n+7) := by
  let L := ContinuousLinearMap.fst ℝ (Positions 4 Y) (Positions 4 Y)
  let R := L.prod (-(ContinuousLinearMap.snd ℝ (Positions 4 Y) (Positions 4 Y)))
  have h := reversible_discrepancy_isBigO (k := 2*n+4) (R := R)
    ((spec p).analytic_atTime (analytic p) (2*π) 0 (mem_univ _))
    ((spec q).analytic_atTime (analytic q) (2*π) 0 (mem_univ _))
    (Census.reversible (spec p) (regular p) (2*π))
    (Census.reversible (spec q) (regular q) (2*π))
    (full_linear p) (full_linear q) (phase_bound a b)
  refine ((L.isBigO_comp _ _).trans h).congr_left ?_
  intro z
  have hz : mean Y (rev ((spec p).atTime (2*π) z - (spec q).atTime (2*π) z)).2 = 0 := by
    simp only [rev,Prod.snd_sub,map_neg,map_sub,conserved_mean,sub_self,neg_zero]
  change (_ + step Y (step Y (rev ((spec p).atTime (2*π) z -
    (spec q).atTime (2*π) z)))).1 = _
  rw [step_twice hz]
  rfl

/-- With zero initial velocity the position difference is of order at least 2n+7,
uniformly in every initial position near the equilibrium. -/
theorem position_rest_bound (a : Agree n p q) (b : Balanced n p q) :
    (fun x : Positions 4 Y => posMap (spec p) (2*π) (x,0) -
      posMap (spec q) (2*π) (x,0)) =O[𝓝 0] fun x => ‖x‖ ^ (2*n+7) := by
  let j := ContinuousLinearMap.inl ℝ (Positions 4 Y) (Positions 4 Y)
  have h := (position_reversal a b).comp_tendsto (show Tendsto j (𝓝 0) (𝓝 0) by
    simpa only [map_zero] using j.continuous.tendsto 0)
  have b := h.trans ((j.isBigO_id _).norm_right.norm_left.pow (2*n+7))
  refine (b.const_smul_left ((2:ℝ)⁻¹)).congr_left ?_
  intro x
  have hz : rev (step Y (step Y (j x))) = j x := by
    rw [step_twice (show mean Y (j x).2 = 0 from map_zero _)]
    change (x,-(0 : Positions 4 Y)) = (x,0)
    rw [neg_zero]
  simp only [Pi.smul_apply,Function.comp_apply,hz,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

/-- All derivatives through order 2n+6 of the position-only launch experiment
agree, with the edge labels held fixed throughout. -/
theorem position_at_rest (a : Agree n p q) (b : Balanced n p q) :
    AtRest (2*n+6) (posMap (spec (Y := Y) p) (2*π)) (posMap (spec q) (2*π)) := by
  let j := ContinuousLinearMap.inl ℝ (Positions 4 Y) (Positions 4 Y)
  have ha (d : RingData) : AnalyticOnNhd ℝ (fun x : Positions 4 Y =>
      posMap (spec d) (2*π) (x,0)) univ :=
    fun x _ => (posMap_analytic (spec d) (analytic d) (2*π) (j x) (mem_univ _)).comp
      (j.analyticAt x)
  exact fun i hi => analytic_jet_eq_of_isBigO (ha p) (ha q)
    (position_rest_bound a b) i (Nat.lt_succ_of_le hi)


theorem rest_jet (g : Grids r) (hr : 1 ≤ r) :
    AtRest (4*r+4) (posMap (spec (Y := Y) (first g)) (2*π))
      (posMap (spec (second g)) (2*π)) := by
  rw [show 4*r+4 = 2*(2*r-1)+6 by omega]
  exact position_at_rest (agree g) (balanced g)

assert_kernel_only conserved_mean
assert_kernel_only position_reversal
assert_kernel_only position_rest_bound
assert_kernel_only position_at_rest
assert_kernel_only rest_jet
end Sharp
end TetraStereo.Engine.RingSaddle.Passage
end
