import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockPeano

/-!
# The fifth resting position jet distinguishes all nonnegative times

Initial positions need only vary on the visible subspace. The first
and third orders force a common linear return. The fifth then makes
the leading squared-speed difference vanish by the chord estimate.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology
open Endpoint Refocus

namespace Clock

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T P J : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {N : ℝ → X → X}
  {L M K : Set ℝ} {h t s k : ℝ} {x y z d : X}


open Radial
open scoped ContDiff

variable [FiniteDimensional ℝ X] {w : ℝ} {Z : Submodule ℝ X} {m : ℕ}

def restMap (Z : Submodule ℝ X) (hc : Complete F) (t : ℝ) (x : Z) :=
  posMap hc t ((x : X),0)

theorem rest_ray (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (heq : MatchAt 5 (restMap Z hc t) (restMap Z hc s)) (hz : z ∈ Z) (hm : m ≤ 5) :
    Tendsto (fun ρ : ℝ => (ρ^m)⁻¹ • (posMap hc t (ρ • z,0) - posMap hc s (ρ • z,0)))
      (𝓝[≠] 0) (𝓝 0) := by
  have h (u : ℝ) : ContDiff ℝ ∞ (restMap Z hc u) := by
    exact (posMap_analytic hc af u).contDiff.comp
      (show ContDiff ℝ ∞ (fun x : Z => ((x : X),(0:X))) from
        Z.subtypeL.contDiff.prodMk contDiff_const)
  exact jet_sub_ray (h t) (h s) (fun i hi => heq i (hi.trans hm)) (⟨z,hz⟩ : Z)

theorem return_fifth (c : Cubic F P A T N) (hc : Complete F)
    (af : AnalyticOnNhd ℝ F univ) (hw : Work F U)
    (a : Wave w) (hm : z ∈ Z) (hz : P z = w • z) (hn : T z ≠ 0)
    (hs : 0 ≤ s) (hst : s < t)
    (heq : MatchAt 5 (restMap Z hc t) (restMap Z hc s)) :
    a.S t = 0 ∧ a.S s = 0 := by
  have ef : fderiv ℝ F 0 z = w • z := by rw [c.derivative af.contDiff,hz]
  have lim (u : ℝ) : Tendsto (fun ρ => ray hc z ρ u) (𝓝[≠] 0) (𝓝 (a.C u • z)) := by
    rw [← eigen_rest hc af c.still ef a.motion a.S0 a.C0]
    have e : Continuous (fun ρ => ray hc z ρ u) :=
      (ray_cont hc af z).comp (continuous_id'.prodMk continuous_const)
    exact e.continuousWithinAt.tendsto
  have cs : a.C t = a.C s := by
    have nz : z ≠ 0 := by intro e; simp [e] at hn
    apply smul_left_injective ℝ nz
    apply sub_eq_zero.mp
    refine tendsto_nhds_unique ((lim t).sub (lim s))
      ((rest_ray hc af heq hm (by decide : 1 ≤ 5)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [pow_one,ray_exact hc af c.still,ray_exact hc af c.still,← smul_sub,
      inv_smul_smul₀ (show ρ ≠ 0 from hρ)]
  have eq : drift hc N z a t 0 = drift hc N z a s 0 := by
    have dl (u : ℝ) : Tendsto (drift hc N z a u) (𝓝[≠] 0) (𝓝 (drift hc N z a u 0)) :=
      (drift_cont c hc af z a u).continuousWithinAt.tendsto
    have hh := ((innerSL ℝ z).continuous.tendsto 0).comp
      (rest_ray hc af heq hm (by decide : 3 ≤ 5))
    rw [map_zero] at hh
    apply sub_eq_zero.mp
    refine tendsto_nhds_unique ((dl t).sub (dl s)) (hh.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [Function.comp_apply,innerSL_apply_apply,real_inner_smul_right,inner_sub_right,
      posMap,posMap,position_exact c hc af hw a hz,position_exact c hc af hw a hz,
      cs,add_sub_add_left_eq_sub,← mul_sub,
      inv_mul_cancel_left₀ (pow_ne_zero 3 (show ρ ≠ 0 from hρ))]
  have nh : ⟪z,N 0 z⟫_ℝ ≠ 0 := fun h => hn (c.strict z h)
  rw [drift_zero c hc af a hz,drift_zero c hc af a hz] at eq
  exact (a.returns hs hst cs (by linarith [mul_right_cancel₀ nh eq])).2

theorem distinct_fifth (c : Cubic F P A T N) (r : Split F U A T)
    (af : AnalyticOnNhd ℝ F univ) (hl : h ∈ L) (hn : h ≠ 0)
    (ht : ∃ d, T d ≠ 0) (hs : 0 ≤ s) (hst : s < t)
    (heq : MatchAt 5 (restMap (quiet A T L)ᗮ r.complete t)
      (restMap (quiet A T L)ᗮ r.complete s)) : False := by
  classical
  obtain ⟨n,B,j,hB⟩ := c.visible_basis r hl hn
  obtain ⟨i,hi⟩ := active_index hl hn B ht
  let z := (B i : X)
  have hz : z ∈ (quiet A T L)ᗮ := (B i).property
  let a := fun i => Classical.choice (wave_exists (j i))
  have ret (l : Fin n) (h : T (B l : X) ≠ 0) : (a l).S t = 0 ∧ (a l).S s = 0 :=
    return_fifth c r.complete af r.work (a l) (B l).property (hB l) h hs hst heq
  have orth (l : Fin n) (h : T (B l : X) = 0) : ⟪(B l : X),z⟫_ℝ = 0 :=
    B.inner_eq_zero (show l ≠ i from fun e => hi (e ▸ h))
  let rate (l : Fin n) := if T (B l : X) = 0 then 0 else
    Wave.factor (j i) (j l) * ⟪(B l : X),N 0 z⟫_ℝ
  have pos : 0 < ∑ l, (rate l)^2 := by
    have nz : ⟪z,N 0 z⟫_ℝ ≠ 0 := fun e => hi (c.strict _ e)
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero ?_⟩
    rw [show rate i = _ from if_neg hi]
    exact mul_ne_zero (Wave.factor_self _).ne' nz
  let total := fun u ρ => ∑ l, speedTerm r.complete z (B l : X) u ρ
  have lim (u : ℝ) (ru : ∀ l, T (B l : X) ≠ 0 → (a l).S u = 0) :
      Tendsto (total u) (𝓝[≠] 0) (𝓝 (u^2 * ∑ l, (rate l)^2)) := by
    rw [Finset.mul_sum]
    exact tendsto_finset_sum Finset.univ (fun l _ =>
      speed_rate c r af (a i) (a l) (hB i) (hB l) (ru i hi) (ru l) (orth l))
  have zero := speed_peano c r.complete af r.work (rest_ray r.complete af heq hz le_rfl)
  have eq := tendsto_nhds_unique ((lim t (fun l e => (ret l e).1)).sub
    (lim s (fun l e => (ret l e).2))) (zero.congr' (Eventually.of_forall fun ρ => by
      dsimp only [total]
      rw [speed_sum r hl hn B hz,speed_sum r hl hn B hz]))
  nlinarith [mul_right_cancel₀ pos.ne' (sub_eq_zero.mp eq)]

theorem fifth_iff (c : Cubic F P A T N) (r : Split F U A T)
    (af : AnalyticOnNhd ℝ F univ) (hl : h ∈ L) (hn : h ≠ 0)
    (ht : ∃ d, T d ≠ 0) (hs : 0 ≤ s) (ht' : 0 ≤ t) :
    MatchAt 5 (restMap (quiet A T L)ᗮ r.complete t)
      (restMap (quiet A T L)ᗮ r.complete s) ↔ t = s := by
  constructor
  · intro he
    rcases lt_trichotomy s t with lt|eq|gt
    · exact (distinct_fifth c r af hl hn ht hs lt he).elim
    · exact eq.symm
    · exact (distinct_fifth c r af hl hn ht ht' gt (fun i hi => (he i hi).symm)).elim
  · rintro rfl i _
    rfl

assert_kernel_only restMap
assert_kernel_only rest_ray
assert_kernel_only return_fifth
assert_kernel_only distinct_fifth
assert_kernel_only fifth_iff

end Clock

end TetraStereo.Engine.RingSaddle.Passage
end
