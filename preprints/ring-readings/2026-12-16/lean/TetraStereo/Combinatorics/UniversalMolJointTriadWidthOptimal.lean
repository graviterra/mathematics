import TetraStereo.Combinatorics.UniversalMolJointTriadWidthGap

/-!
# Sharp ambiguity for a bounded change in report per unit displacement

Only opposite samples on the planar boundary enter the calibration.
Every L-Lipschitz reading on that one-parameter family satisfies it.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
open Set

variable {f : Map4 → ℝ} {r L δ : ℝ}

def Calibrated (f : Map4 → ℝ) (L : ℝ) :=
  ∀ s : ℝ, 0 < s → s < 2 → |f (edge s) - f (edge (-s))| ≤ 2*L*s

theorem bottleneck (cont : ContinuousOn f (Realizes rows)) (h : Noisy f δ r)
    (pos : 0 ≤ δ) (cal : Calibrated f L) (scale : 0 < L) :
    min 4 (2+2*δ/L) ≤ r := by
  by_contra! small
  obtain ⟨four,lt⟩ := lt_min_iff.mp small
  have base := lower cont (exact_of_noisy h pos)
  have u : r-2 < min 2 (2*δ/L) := lt_min (by linarith) (by linarith)
  obtain ⟨s,r1,top⟩ := exists_between u
  obtain ⟨hi,rate⟩ := lt_min_iff.mp top
  have lo : 0 < s := by linarith
  have cap := (forced_gap cont h pos lo hi (by linarith)).trans_le (cal s lo hi)
  linarith only [cap,(lt_div_iff₀ scale).mp rate]

noncomputable def contrast (L : ℝ) (p : Map4) := L/2 * (A p - B p)

theorem contrast_continuous (L : ℝ) : ContinuousOn (contrast L) (Realizes rows) := by
  unfold contrast A B
  fun_prop

theorem calibrated_contrast (scale : 0 < L) : Calibrated (contrast L) L := by
  intro s lo hi
  obtain ⟨_,a,b⟩ := planar (by linarith : -2 < s) hi
  obtain ⟨_,c,d⟩ := planar (by linarith : -2 < -s) (by linarith)
  rw [contrast,contrast,a,b,c,d,abs_le]
  constructor <;> linarith only [mul_pos scale lo]

theorem contrast_bound (δ : ℝ) (scale : 0 < L) :
    Noisy (contrast L) δ (min 4 (2+2*δ/L)) := by
  intro p q hp hq close
  obtain ⟨a,b,c⟩ := (show Feasible (A p) (B p) from necessary hp)
  obtain ⟨u,v,w⟩ := (show Feasible (A q) (B q) from necessary hq)
  unfold contrast at close
  obtain ⟨down,up⟩ := abs_le.mp close
  have eq := div_mul_cancel₀ (2*δ) scale.ne'
  have hi : (A p - B p) - (A q - B q) ≤ 2*(2*δ/L) := by
    apply (mul_le_mul_iff_left₀ scale).mp
    linarith only [eq,up]
  have lo : (A q - B q) - (A p - B p) ≤ 2*(2*δ/L) := by
    apply (mul_le_mul_iff_left₀ scale).mp
    linarith only [eq,down]
  constructor <;> apply le_min <;> rw [abs_le] <;> constructor <;>
    linarith only [a,b,c,u,v,w,hi,lo]

theorem minimax (scale : 0 < L) (pos : 0 ≤ δ) :
    (∃ f, ContinuousOn f (Realizes rows) ∧ Calibrated f L ∧ Noisy f δ r) ↔
      min 4 (2+2*δ/L) ≤ r := by
  refine ⟨fun ⟨_,c,k,b⟩ => bottleneck c b pos k scale,fun le => ?_⟩
  refine ⟨contrast L,contrast_continuous L,calibrated_contrast scale,?_⟩
  intro p q hp hq close
  obtain ⟨a,b⟩ := contrast_bound δ scale p q hp hq close
  exact ⟨a.trans le,b.trans le⟩

assert_kernel_only bottleneck
assert_kernel_only contrast_continuous
assert_kernel_only calibrated_contrast
assert_kernel_only contrast_bound
assert_kernel_only minimax

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
