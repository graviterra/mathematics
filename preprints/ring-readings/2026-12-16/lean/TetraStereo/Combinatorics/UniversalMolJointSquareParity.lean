import TetraStereo.Combinatorics.UniversalMolJointSquareCore
import TetraStereo.Combinatorics.UniversalMolJointSquarePath

/-!
# Separating the centre of a square from every boundary value

The image of a small circuit around the centre has no periodic square
root after subtracting the centre value. If the centre value were
repeated at a boundary point, moving the subtracted value slightly
inward from that point would contract the circuit away from zero.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square
open Set

abbrev Tube := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 2

structure Parity where
  carries : (ℝ → ℂ) → Prop
  constant : ∀ z : ℂ, carries (fun _ => z)
  odd : ∀ g : ℝ → ℂ, (∀ t ∈ Icc (0:ℝ) 2, g t ≠ 0) →
    (∀ t ∈ Icc (0:ℝ) 1, g (t+1) = -g t) → ¬ carries g
  sweep : ∀ H : ℝ → ℝ → ℂ, ContinuousOn (Function.uncurry H) Tube →
    (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 2, H s t ≠ 0) →
    (∀ s ∈ Icc (0:ℝ) 1, H s 0 = H s 2) → carries (H 0) → carries (H 1)

theorem rim {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) : size (path t) = 1 := boundary ht

theorem rim_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) : path t ∈ box :=
  (mem_box _).mpr (rim ht).le

variable (P : Parity) {F : Point → ℂ} (c : ContinuousOn F box) (inj : InjOn F core)

noncomputable def small (F : Point → ℂ) (t : ℝ) :=
  F ((1/2:ℝ) • path t) - F 0

theorem half {t : ℝ} (ht : t ∈ Icc (0:ℝ) 2) : (1/2:ℝ) • path t ∈ core :=
  inside (rim ht) (by norm_num) (by norm_num)

include c inj in
theorem turn : ¬ P.carries (small F) := by
  let H (s t : ℝ) := F ((1/2:ℝ) • path t) - F ((-s/2) • path t)
  have nz (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) :
      H s t ≠ 0 := by
    apply sub_ne_zero.mpr
    apply inj.ne (half ht) (inside (rim ht) (by linarith [hs.2]) (by linarith [hs.1]))
    exact different (rim ht) (by linarith [hs.1])
  have smooth : ContinuousOn (Function.uncurry H) Tube := by
    have a : Continuous (fun z : Point => (1/2:ℝ) • path z.2) :=
      continuous_const.smul (continuous_path.comp continuous_snd)
    have b : Continuous (fun z : Point => (-z.1/2) • path z.2) :=
      (continuous_fst.neg.div_const 2).smul (continuous_path.comp continuous_snd)
    have bc : MapsTo (fun z : Point => (-z.1/2) • path z.2) Tube box := by
      intro z h
      exact subset (inside (rim h.2) (by linarith [h.1.2]) (by linarith [h.1.1]))
    exact (c.comp a.continuousOn (fun _ h => subset (half h.2))).sub (c.comp b.continuousOn bc)
  intro h
  apply P.odd (H 1) (nz 1 (by simp))
  · intro t ht
    simp only [H,antipode ht,smul_neg,neg_div,neg_smul,neg_neg,neg_sub]
  apply P.sweep H smooth nz (by intro s _; unfold H; rw [closed])
  simpa only [H,neg_zero,zero_div,zero_smul,small] using h

assert_kernel_only turn
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square
