import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderPointProbes

/-!
# Simultaneous unbounded ambiguity

Fix finitely many positions and linear measurements. If each one can
change under some matching gradient rival, then a single complete C¹
gradient rival on the original schedule changes all of them by more
than any prescribed threshold. A common geometric sequence of force
discrepancies realizes this divergence.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h t k : ℝ} {x y d : X}

open Filter
variable {ι Y : Type} [Finite ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {J : ι → X →ₗ[ℝ] Y} {p : ι → X} {e : X}

theorem geometric_escape {u v : Y} (hu : u ≠ 0) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C < ‖v + ((9:ℝ)^n-1) • u‖ := by
  have hs := norm_pos_iff.mpr hu
  have lim := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (9:ℝ) by norm_num)
  filter_upwards [lim.eventually (eventually_gt_atTop ((C+‖v‖)/‖u‖+1))] with n hn
  have hp := (div_lt_iff₀ hs).mp (lt_sub_iff_add_lt.mpr hn)
  have hi := norm_sub_le (v+((9:ℝ)^n-1) • u) v
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at hi
  exact lt_of_add_lt_add_right (hp.trans_le
    ((mul_le_mul_of_nonneg_right (le_abs_self _) hs.le).trans hi))

variable [FiniteDimensional ℝ X]

theorem Split.repeated_line (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (he : e ∈ flipSpace A T L) :
    ∃ (B : X → X) (μ : ℝ), 0 < μ ∧ ∀ n : ℕ, ∀ b ∈ fixedSpace A T L,
      ∃ (G : X → X) (V : X → ℝ), Complete G ∧ ContDiff ℝ 1 G ∧ Work G V ∧
      observation F L = observation G L ∧
      ∀ x, F x - G x = B x + ((9:ℝ)^n-1) • ((μ*⟪e,x⟫_ℝ) • e + b) := by
  by_cases h : e = 0
  · refine ⟨fun _ => 0,1,one_pos,fun n b hb => ?_⟩
    obtain ⟨V,hg,reg,hv,eq⟩ := r.constant_shift_full hl hn
      ((fixedSpace A T L).smul_mem ((9:ℝ)^n-1) hb)
    exact ⟨_,V,hg,reg,hv,eq,fun x => by simp [h]⟩
  have witness : ∃ d k, Resonance A T L d k ∧ changesSign L k := by
    by_contra h0
    have hz : flipSpace A T L ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro d ⟨k,u,s⟩
      exact False.elim (h0 ⟨d,k,u,s⟩)
    exact h (hz he)
  obtain ⟨d,k,u,s⟩ := witness
  let a := ‖e‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr h)
  obtain ⟨B,rep⟩ := r.repeated_shift hl hn u s
    ((flipSpace A T L).smul_mem a he) (norm_smul_inv_norm h)
  refine ⟨B,k^2*a^2,mul_pos (pow_pos u.positive _) (pow_pos ha _),fun n b hb => ?_⟩
  obtain ⟨G,V,hg,reg,hv,eq,diff⟩ :=
    rep n _ ((fixedSpace A T L).smul_mem ((9:ℝ)^n-1) hb)
  refine ⟨G,V,hg,reg,hv,eq,fun x => ?_⟩
  rw [diff,real_inner_smul_left,smul_add,smul_smul,smul_smul,add_assoc]
  congr 3
  ring

theorem Split.simultaneous_probes (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (ha : ∀ i, ∃ d ∈ missedAt F L (p i), J i d ≠ 0) (C : ℝ) :
    ∃ (G : X → X) (V : X → ℝ), Complete G ∧ ContDiff ℝ 1 G ∧ Work G V ∧
      observation F L = observation G L ∧ ∀ i, C < ‖J i (F (p i) - G (p i))‖ := by
  obtain ⟨e,he,slope⟩ := r.simultaneous_slope hl hn ha
  obtain ⟨B,μ,hμ,rep⟩ := r.repeated_line hl hn he
  obtain ⟨b,hb,ne⟩ := slope μ hμ.ne'
  obtain ⟨n,large⟩ := (eventually_all.mpr (fun i =>
    geometric_escape (v := J i (B (p i))) (ne i) C)).exists
  obtain ⟨G,V,hg,reg,hv,eq,diff⟩ := rep n b hb
  refine ⟨G,V,hg,reg,hv,eq,fun i => ?_⟩
  rw [diff,map_add,map_smul]
  exact large i

assert_kernel_only geometric_escape
assert_kernel_only Split.repeated_line
assert_kernel_only Split.simultaneous_probes

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
