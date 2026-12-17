import TetraStereo.Combinatorics.UniversalMolJointSquareParity
/-!
# The image of an interior centre cannot be repeated on the rim

Contract the inner loop while sliding the subtracted rim point inward.
Their radii differ by one half throughout.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square
open Set

variable (P : Parity) {F : Point → ℂ} (c : ContinuousOn F box) (inj : InjOn F core)

include c inj P in
theorem avoid {b : Point} (bd : size b = 1) : F b ≠ F 0 := by
  intro e
  let H (s t : ℝ) := F ((s/2) • path t) - F (((s+1)/2) • b)
  have nz (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) :
      H s t ≠ 0 := by
    apply sub_ne_zero.mpr
    have l := hs.1
    have u := hs.2
    have p := inside (rim ht) (a := s/2) (by linarith) (by linarith)
    rcases u.eq_or_lt with rfl|lt
    · rw [show ((1:ℝ)+1)/2 = 1 by norm_num,one_smul,e]
      apply inj.ne p center
      simpa only [zero_smul] using different (rim ht) (by norm_num : (1:ℝ)/2 ≠ 0)
    apply inj.ne p (inside bd (by linarith) (by linarith))
    apply distinct (rim ht) bd
    rw [abs_of_nonneg (by linarith : 0 ≤ s/2),abs_of_nonneg (by linarith : 0 ≤ (s+1)/2)]
    linarith
  have smooth : ContinuousOn (Function.uncurry H) Tube := by
    have a : Continuous (fun z : Point => (z.1/2) • path z.2) :=
      (continuous_fst.div_const 2).smul (continuous_path.comp continuous_snd)
    have d : Continuous (fun z : Point => ((z.1+1)/2) • b) := by fun_prop
    refine (c.comp a.continuousOn ?_).sub (c.comp d.continuousOn ?_)
    · intro z h
      exact outside (rim h.2) (by linarith [h.1.1]) (by linarith [h.1.2])
    intro z h
    exact outside bd (by linarith [h.1.1]) (by linarith [h.1.2])
  have z : P.carries (H 0) := by
    simpa only [H,zero_div,zero_smul] using P.constant (F 0 - F ((((0:ℝ)+1)/2) • b))
  have h := P.sweep H smooth nz (by intro s _; unfold H; rw [closed]) z
  apply turn P c inj
  simpa only [H,show ((1:ℝ)+1)/2 = 1 by norm_num,one_smul,e,small] using h

assert_kernel_only avoid
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square
