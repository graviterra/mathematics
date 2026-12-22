import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionSharp

/-!
# What launching from rest misses on the labelled square

For two reversible maps with common linear part S and discrepancy D,
reversal implies D(R S z) + S R D(z) vanishes two orders beyond D
when the first nonlinear terms are cubic. At rest both linear transports
act trivially on the position discrepancy. The velocity discrepancy has
zero mean, so the free drift introduces no correction.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Asymptotics
open scoped Topology

section Reversal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q : E → E} {S R : E →L[ℝ] E} {k : ℕ}

private theorem linear_bound_of_cubic
    (hp : (fun z => P z - S z) =O[𝓝 0] fun z => ‖z‖ ^ 3) :
    P =O[𝓝 0] fun z => ‖z‖ := by
  have hm : (fun z : E => ‖z‖ ^ 3) =O[𝓝 0] fun z => ‖z‖ := by
    simpa only [pow_one] using (jet_norm_pow_mono (E := E) (show 1 ≤ 3 by decide))
  exact ((hp.trans hm).add (S.isBigO_id _).norm_right).congr_left fun z => sub_add_cancel _ _

/-- Reversibility constrains the leading discrepancy, including any linear drift. -/
theorem reversible_discrepancy_isBigO
    (hP : AnalyticAt ℝ P 0) (hQ : AnalyticAt ℝ Q 0)
    (hPR : ∀ z, P (R (P z)) = R z) (hQR : ∀ z, Q (R (Q z)) = R z)
    (hp : (fun z => P z - S z) =O[𝓝 0] fun z => ‖z‖ ^ 3)
    (hq : (fun z => Q z - S z) =O[𝓝 0] fun z => ‖z‖ ^ 3)
    (hd : (fun z => P z - Q z) =O[𝓝 0] fun z => ‖z‖ ^ (k + 1)) :
    (fun z => P (R (S z)) - Q (R (S z)) + S (R (P z - Q z)))
      =O[𝓝 0] fun z => ‖z‖ ^ (k + 3) := by
  have hu := (R.isBigO_comp P _).trans (linear_bound_of_cubic hp)
  have hv := (R.isBigO_comp Q _).trans (linear_bound_of_cubic hq)
  have hs := (R.isBigO_comp S (𝓝 0)).trans (S.isBigO_id _).norm_right
  have hδ := (R.isBigO_comp _ _).trans hd
  have hε := (R.isBigO_comp _ _).trans hq
  simp only [map_sub] at hδ hε
  have ha := analytic_comp_sub_isBigO (m := 2) (hP.sub (S.analyticAt _)) hp hu hv hδ
  have hb := analytic_comp_sub_isBigO (hP.sub hQ) hd hv hs hε
  rw [show 2 + (k+1) = k+3 by omega] at ha
  refine (isBigO_zero _ _ |>.sub (ha.add hb)).congr_left ?_
  intro z
  simp only [Pi.sub_apply,hPR,hQR,map_sub]
  abel

end Reversal

namespace MassCycle.Square.Exchange
open Real Half Endpoint

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The mean velocity is constant for every launch and every assignment. -/
theorem conserved_mean (c : ZMod 4) (z : Positions 4 Y × Positions 4 Y) (t : ℝ) :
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

private theorem full_linear (c : ZMod 4) :
    (fun z => (spec c).atTime (2*π) z - (step Y).comp (step Y) z)
      =O[𝓝 0] fun z => ‖z‖ ^ 3 := by
  have h := half_linear (Y := Y) c
  have b := linear_bound_of_cubic h
  have a := (h.comp_tendsto (b.trans_tendsto tendsto_norm_zero)).trans (b.norm_left.pow 3)
  have d := ((step Y).isBigO_comp _ _).trans h
  rw [double_phase]
  refine (a.add d).congr_left ?_
  intro z
  simp only [Function.comp_apply,map_sub,ContinuousLinearMap.comp_apply]
  abel

private theorem full_difference (c : ZMod 4) :
    (fun z => (spec (Y := Y) c).atTime (2*π) z - (spec (-c)).atTime (2*π) z)
      =O[𝓝 0] fun z => ‖z‖ ^ 7 := by
  rw [double_phase,double_phase]
  exact square_discrepancy_isBigO (m := 2) (k := 4)
    ((spec c).analytic_atTime (analytic c) π 0 (mem_univ _))
    ((spec (-c)).analytic_atTime (analytic (-c)) π 0 (mem_univ _))
    (by simpa using conjugate (Y := Y) (-c) π) (conjugate c π)
    (half_linear c) (half_linear (-c)) (half_match c (-c))

/-- Reversing the launch after the linear full-period drift negates the
position discrepancy through degree eight. -/
theorem position_reversal (c : ZMod 4) :
    (fun z => posMap (spec c) (2*π) (rev (step Y (step Y z))) -
      posMap (spec (-c)) (2*π) (rev (step Y (step Y z))) +
      (posMap (spec c) (2*π) z - posMap (spec (-c)) (2*π) z))
      =O[𝓝 0] fun z => ‖z‖ ^ 9 := by
  let L := ContinuousLinearMap.fst ℝ (Positions 4 Y) (Positions 4 Y)
  let R := L.prod (-(ContinuousLinearMap.snd ℝ (Positions 4 Y) (Positions 4 Y)))
  have h := reversible_discrepancy_isBigO (k := 6) (R := R)
    ((spec c).analytic_atTime (analytic c) (2*π) 0 (mem_univ _))
    ((spec (-c)).analytic_atTime (analytic (-c)) (2*π) 0 (mem_univ _))
    (Census.reversible (spec c) (regular c) (2*π))
    (Census.reversible (spec (-c)) (regular (-c)) (2*π))
    (full_linear c) (full_linear (-c)) (full_difference c)
  refine ((L.isBigO_comp _ _).trans h).congr_left ?_
  intro z
  have hz : mean Y (rev ((spec c).atTime (2*π) z - (spec (-c)).atTime (2*π) z)).2 = 0 := by
    simp only [rev,Prod.snd_sub,map_neg,map_sub,conserved_mean,sub_self,neg_zero]
  change (_ + step Y (step Y (rev ((spec c).atTime (2*π) z -
    (spec (-c)).atTime (2*π) z)))).1 = _
  rw [step_twice hz]
  rfl

/-- With zero initial velocity the position difference is of order at least nine,
uniformly in every initial position near the equilibrium. -/
theorem position_rest_bound (c : ZMod 4) :
    (fun x : Positions 4 Y => posMap (spec c) (2*π) (x,0) -
      posMap (spec (-c)) (2*π) (x,0)) =O[𝓝 0] fun x => ‖x‖ ^ 9 := by
  let j := ContinuousLinearMap.inl ℝ (Positions 4 Y) (Positions 4 Y)
  have h := (position_reversal c).comp_tendsto (show Tendsto j (𝓝 0) (𝓝 0) by
    simpa only [map_zero] using j.continuous.tendsto 0)
  have b := h.trans ((j.isBigO_id _).norm_right.norm_left.pow 9)
  refine (b.const_smul_left ((2:ℝ)⁻¹)).congr_left ?_
  intro x
  have hz : rev (step Y (step Y (j x))) = j x := by
    rw [step_twice (show mean Y (j x).2 = 0 from map_zero _)]
    change (x,-(0 : Positions 4 Y)) = (x,0)
    rw [neg_zero]
  simp only [Pi.smul_apply,Function.comp_apply,hz,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

/-- All derivatives through order eight of the position-only launch experiment
agree, with the edge labels held fixed throughout. -/
theorem position_at_rest (c : ZMod 4) :
    AtRest 8 (posMap (spec (Y := Y) c) (2*π)) (posMap (spec (-c)) (2*π)) := by
  let j := ContinuousLinearMap.inl ℝ (Positions 4 Y) (Positions 4 Y)
  have ha (d : ZMod 4) : AnalyticOnNhd ℝ (fun x : Positions 4 Y =>
      posMap (spec d) (2*π) (x,0)) univ :=
    fun x _ => (posMap_analytic (spec d) (analytic d) (2*π) (j x) (mem_univ _)).comp
      (j.analyticAt x)
  exact fun i hi => analytic_jet_eq_of_isBigO (ha c) (ha (-c))
    (position_rest_bound c) i (Nat.lt_succ_of_le hi)

/-- Some velocity input is essential in any degree-seven position jet that
distinguishes this pair, even when derivatives of degree eight in position
alone are supplied. -/
theorem velocity_necessary [Nontrivial Y] :
    AtRest 8 (posMap (spec (Y := Y) 1) (2*π)) (posMap (spec (-1)) (2*π)) ∧
    MatchAt 6 (posMap (spec (Y := Y) 1) (2*π)) (posMap (spec (-1)) (2*π)) ∧
    ¬ SamePositions (posMap (spec (Y := Y) 1) (2*π)) (posMap (spec (-1)) (2*π)) ∧
    observation (force (Y := Y) 1) {2*π} ≠ observation (force (-1)) {2*π} :=
  ⟨position_at_rest 1,position_sharp.1,position_sharp.2.1,distinct⟩

end MassCycle.Square.Exchange

assert_kernel_only reversible_discrepancy_isBigO
assert_kernel_only MassCycle.Square.Exchange.conserved_mean
assert_kernel_only MassCycle.Square.Exchange.position_reversal
assert_kernel_only MassCycle.Square.Exchange.position_rest_bound
assert_kernel_only MassCycle.Square.Exchange.position_at_rest
assert_kernel_only MassCycle.Square.Exchange.velocity_necessary

end TetraStereo.Engine.RingSaddle.Passage
end
