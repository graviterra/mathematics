import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockVelocity

/-!
# Energy distinguishes two putative resting times

The norm of the first velocity correction on a common linear return
is proportional to the duration. The coefficient is strictly positive
on an active launch and includes any contribution of a third harmonic.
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

open Radial MeasureTheory
variable {w j ρ : ℝ} {f g : ℝ → ℝ} {e : X}

variable [FiniteDimensional ℝ X] {n : ℕ}

theorem active_index (hl : h ∈ L) (hn : h ≠ 0)
    (B : OrthonormalBasis (Fin n) ℝ (quiet A T L)ᗮ) (ht : ∃ x, T x ≠ 0) :
    ∃ i, T (B i : X) ≠ 0 := by
  obtain ⟨x,hx⟩ := ht
  let W := quiet A T L
  let z : Wᗮ := ⟨x - W.starProjection x, Submodule.sub_starProjection_mem_orthogonal x⟩
  have hz : T (z : X) ≠ 0 := by
    change T (x - W.starProjection x) ≠ 0
    rw [map_sub, quiet_dark hl hn (W.starProjection_apply_mem x), sub_zero]
    exact hx
  by_contra! all
  have e : ∑ i, ⟪B i,z⟫_ℝ • (B i : X) = (z : X) := by
    simpa only [map_sum,map_smul] using congrArg Wᗮ.subtype (B.sum_repr' z)
  apply hz
  rw [← e]
  simp only [map_sum,map_smul,all,smul_zero,Finset.sum_const_zero]

theorem speed_sum (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (B : OrthonormalBasis (Fin n) ℝ (quiet A T L)ᗮ) (hz : z ∈ (quiet A T L)ᗮ)
    (t ρ : ℝ) :
    (∑ i, speedTerm r.complete z (B i : X) t ρ) =
      ((ρ^3)⁻¹)^2 * ‖(r.complete.atTime t (ρ • z,0)).2‖^2 := by
  let u : (quiet A T L)ᗮ := ⟨_,remains_visible r hl hn hz t ρ⟩
  simp only [speedTerm,mul_pow,← Finset.mul_sum]
  exact congrArg (fun x : ℝ => ((ρ^3)⁻¹)^2 * x) (B.sum_sq_inner_right u)

theorem speed_rate (c : Cubic F P A T N) (r : Split F U A T)
    (af : AnalyticOnNhd ℝ F univ)
    (a : Wave w) (b : Wave j) (hz : P z = w • z) (he : P e = j • e)
    (ha : a.S t = 0) (hb : T e ≠ 0 → b.S t = 0)
    (ho : T e = 0 → ⟪e,z⟫_ℝ = 0) [Decidable (T e = 0)] :
    Tendsto (speedTerm r.complete z e t) (𝓝[≠] 0)
      (𝓝 (t^2 * (if T e = 0 then 0 else Wave.factor w j * ⟪e,N 0 z⟫_ℝ)^2)) := by
  split_ifs with ht
  · simp only [zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun ρ =>
      (speed_silent c r he ht (ho ht) t ρ).symm)
  exact speed_limit_active c r.complete af r.work a b hz he ha (hb ht)

theorem distinct_times (c : Cubic F P A T N) (r : Split F U A T)
    (af : AnalyticOnNhd ℝ F univ) (hl : h ∈ L) (hn : h ≠ 0)
    (ht : ∃ d, T d ≠ 0) (hs : 0 ≤ s) (hst : s < t)
    (heq : ∀ z ∈ (quiet A T L)ᗮ, (r.complete.atTime t (z,0)).1 =
      (r.complete.atTime s (z,0)).1) : False := by
  classical
  obtain ⟨n,B,j,hB⟩ := c.visible_basis r hl hn
  obtain ⟨i,hi⟩ := active_index hl hn B ht
  let z := (B i : X)
  have hz : z ∈ (quiet A T L)ᗮ := (B i).property
  let a := fun i => Classical.choice (wave_exists (j i))
  have ret (l : Fin n) (h : T (B l : X) ≠ 0) : (a l).S t = 0 ∧ (a l).S s = 0 :=
    return_axis c r.complete af r.work (a l) (hB l) h hs hst
      (fun ρ => heq _ ((quiet A T L)ᗮ.smul_mem ρ (B l).property))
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
  have eq (ρ : ℝ) : total t ρ = total s ρ := by
    dsimp only [total]
    rw [speed_sum r hl hn B hz,speed_sum r hl hn B hz]
    have e := (r.complete.run (ρ • z,0)).energy r.work s t
    have eq := heq _ ((quiet A T L)ᗮ.smul_mem ρ hz)
    simp only [Complete.atTime] at eq
    rw [eq,add_left_inj] at e
    unfold kinetic at e
    exact congrArg (fun x : ℝ => ((ρ^3)⁻¹)^2*x) ((div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp e)
  have same := tendsto_nhds_unique (lim t (fun l e => (ret l e).1))
    ((lim s (fun l e => (ret l e).2)).congr' (Eventually.of_forall fun ρ => (eq ρ).symm))
  nlinarith [mul_right_cancel₀ pos.ne' same]

theorem separates_of_active (c : Cubic F P A T N) (r : Split F U A T)
    (af : AnalyticOnNhd ℝ F univ) (hl : h ∈ L) (hn : h ≠ 0)
    (ht : ∃ d, T d ≠ 0) : separates r.complete (outside (quiet A T L)) := by
  intro s t hs ht' eq
  have same (z : X) (hz : z ∈ (quiet A T L)ᗮ) :
      (r.complete.atTime s (z,0)).1 = (r.complete.atTime t (z,0)).1 := by
    simpa only [outside_apply,(Submodule.starProjection_apply_eq_zero_iff _).mpr hz,sub_zero]
      using eq z
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim (distinct_times c r af hl hn ht hs h (fun z hz => (same z hz).symm))
  · exact h
  · exact False.elim (distinct_times c r af hl hn ht ht' h same)

assert_kernel_only active_index
assert_kernel_only speed_sum
assert_kernel_only speed_rate
assert_kernel_only distinct_times
assert_kernel_only separates_of_active

end Clock

end TetraStereo.Engine.RingSaddle.Passage
end
