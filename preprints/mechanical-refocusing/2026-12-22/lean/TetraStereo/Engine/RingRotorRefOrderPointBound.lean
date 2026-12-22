import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderPointRepeat

/-!
# A bounded pointwise ambiguity is zero

It suffices to test boundedness of a linear measurement of the force
against complete C¹ gradient rivals on the original schedule. In the
bounded case even arbitrary gradient rivals on other schedules have
the same measured force.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h t k : ℝ} {x y d : X}

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {J : X →ₗ[ℝ] Y} {e : X}

/-- Test only complete smooth rivals with the original set of lags. -/
def boundedAt (F : X → X) (L : Set ℝ) (x : X) (J : X →ₗ[ℝ] Y) :=
  ∃ C : ℝ, ∀ (G : X → X) (V : X → ℝ), Complete G → ContDiff ℝ 1 G →
    Work G V → observation F L = observation G L → ‖J (F x - G x)‖ ≤ C

theorem geometric_bounded_zero {u v : Y} {C : ℝ}
    (hb : ∀ n : ℕ, ‖v + ((9:ℝ)^n-1) • u‖ ≤ C) : u = 0 := by
  by_contra h
  have hu := norm_pos_iff.mpr h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((C+‖v‖)/‖u‖+1) (show 1 < (9:ℝ) by norm_num)
  have lt := (div_lt_iff₀ hu).mp (lt_sub_iff_add_lt.mpr hn)
  have hi : ‖((9:ℝ)^n-1) • u‖ ≤ C+‖v‖ := by
    have t := (norm_sub_le (v+((9:ℝ)^n-1) • u) v).trans
      (add_le_add_left (hb n) ‖v‖)
    simpa only [add_sub_cancel_left] using t
  rw [norm_smul,Real.norm_eq_abs] at hi
  exact lt.not_ge ((mul_le_mul_of_nonneg_right (le_abs_self _) hu.le).trans hi)

theorem boundedAt.of_zero (hz : ∀ d ∈ missedAt F L x, J d = 0) : boundedAt F L x J := by
  refine ⟨0,fun G V _ _ hv he => ?_⟩
  rw [hz _ ⟨G,V,L,hv,he,rfl⟩,norm_zero]

variable [FiniteDimensional ℝ X]

theorem Split.fixed_le_ker (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hb : boundedAt F L x J) : fixedSpace A T L ≤ LinearMap.ker J := by
  intro d hd
  obtain ⟨C,hC⟩ := hb
  apply geometric_bounded_zero (v := 0) (C := C)
  intro n
  let b := (9:ℝ)^n-1
  obtain ⟨V,hg,reg,hv,eq⟩ := r.constant_shift_full hl hn ((fixedSpace A T L).smul_mem b hd)
  simpa only [sub_sub_cancel,map_smul,zero_add,LinearMap.mem_ker,b] using
    hC _ V hg reg hv eq

theorem Split.flip_test_zero (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hb : boundedAt F L x J) (u : Resonance A T L d k) (hf : changesSign L k)
    (he : e ∈ flipSpace A T L) (hx : ⟪e,x⟫_ℝ ≠ 0) : J e = 0 := by
  have hne : e ≠ 0 := by
    intro h
    simp [h] at hx
  let a := ‖e‖⁻¹
  have ha : a ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hne)
  have hunit : ‖a • e‖ = 1 := norm_smul_inv_norm hne
  obtain ⟨B,rep⟩ := r.repeated_defect hl hn u hf ((flipSpace A T L).smul_mem a he) hunit
  obtain ⟨C,hC⟩ := hb
  have zero : (k^2 * ⟪a • e,x⟫_ℝ) • J (a • e) = 0 := by
    apply geometric_bounded_zero (v := J (B x)) (C := C)
    intro n
    obtain ⟨G,V,hg,reg,hv,eq,diff⟩ := rep n
    have h := hC G V hg reg hv eq
    rw [diff,map_add,map_smul,mul_assoc] at h
    rwa [smul_smul]
  rw [map_smul,real_inner_smul_left] at zero
  exact (smul_eq_zero.mp ((smul_eq_zero.mp zero).resolve_left
    (mul_ne_zero (pow_ne_zero _ u.positive.ne') (mul_ne_zero ha hx)))).resolve_left ha

theorem Split.resonant_le_ker (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hb : boundedAt F L x J) (hx : x ∉ (flipSpace A T L)ᗮ) :
    resonantSpace A T L ≤ LinearMap.ker J := by
  have witness : ∃ v ∈ flipSpace A T L, ⟪v,x⟫_ℝ ≠ 0 := by
    by_contra! hs
    exact hx hs
  obtain ⟨v,hv,hvx⟩ := witness
  refine Submodule.span_le.mpr ?_
  rintro d ⟨k,u⟩
  by_cases hf : changesSign L k
  · have test {w : X} (hw : w ∈ flipSpace A T L) (ht : ⟪w,x⟫_ℝ ≠ 0) :=
      r.flip_test_zero hl hn hb u hf hw ht
    have hd : d ∈ flipSpace A T L := Submodule.subset_span ⟨k,u,hf⟩
    by_cases he : ⟪d,x⟫_ℝ = 0
    · have a := test ((flipSpace A T L).add_mem hd hv) (by rwa [inner_add_left,he,zero_add])
      rwa [map_add,test hv hvx,add_zero] at a
    · exact test hd he
  · exact r.fixed_le_ker hl hn hb ⟨Submodule.subset_span ⟨k,u⟩,u.perp_flipSpace r.symm hf⟩

theorem Split.boundedAt_iff (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0) :
    boundedAt F L x J ↔ ∀ d ∈ missedAt F L x, J d = 0 := by
  refine ⟨fun hb d hd => ?_,boundedAt.of_zero⟩
  by_cases hx : x ∈ (flipSpace A T L)ᗮ
  · exact r.fixed_le_ker hl hn hb (r.missedAt_fixed_le hl hn hx hd)
  · exact r.resonant_le_ker hl hn hb hx (r.missedAt_le hl hn x hd)

theorem Split.missedAt_span (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hx : x ∉ (flipSpace A T L)ᗮ) :
    Submodule.span ℝ (missedAt F L x) = resonantSpace A T L := by
  refine le_antisymm (Submodule.span_le.mpr (r.missedAt_le hl hn x)) ?_
  let J := (outside (Submodule.span ℝ (missedAt F L x))).toLinearMap
  have hb : boundedAt F L x J :=
    boundedAt.of_zero (fun d hd => outside_zero.mpr (Submodule.subset_span hd))
  exact fun d hd => outside_zero.mp (r.resonant_le_ker hl hn hb hx hd)

assert_kernel_only boundedAt
assert_kernel_only geometric_bounded_zero
assert_kernel_only boundedAt.of_zero
assert_kernel_only Split.fixed_le_ker
assert_kernel_only Split.flip_test_zero
assert_kernel_only Split.resonant_le_ker
assert_kernel_only Split.boundedAt_iff
assert_kernel_only Split.missedAt_span

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
