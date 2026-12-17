import TetraStereo.Combinatorics.UniversalMolJointRenameAttainLock
import TetraStereo.Combinatorics.UniversalMolJointRoot

/-!
# The optimal noisy bound precludes exact separation of replayable rings

For a gain L and error radius δ in [L,2L), attaining the optimal noisy
major-diagonal guarantee forces exact collisions. The collapsed region
contains a family parametrized by a whole interval of rational minor
diagonals, all with algebraic Cartesian coordinates.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open HexagonStrip HexagonCage Rename Moment

private theorem root_rat {x : ℝ} (nonneg : 0 ≤ x) (u : ℚ) (eq : (u : ℝ) = x) :
    IsAlgebraic ℚ (Real.sqrt x) := by
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [Real.sq_sqrt nonneg,← eq]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) u)

theorem rational_sample {a b : ℚ} (fit : Ordered a b) :
    Replays rows (sample a b) ∧ ∀ i j, IsAlgebraic ℚ (sample a b i j) := by
  have ha := fit.1.trans_le fit.2.1
  have hb := fit.1
  have x := root_rat (by positivity : 0 ≤ (a:ℝ)/4) (a/4) (by push_cast; rfl)
  have y := root_rat (by positivity : 0 ≤ (b:ℝ)/4) (b/4) (by push_cast; rfl)
  have z := root_rat (by linarith only [fit.2.2] : 0 ≤ 1-(a:ℝ)/4-b/4)
    (1-a/4-b/4) (by push_cast; rfl)
  have neg {t : ℝ} (h : IsAlgebraic ℚ t) : IsAlgebraic ℚ (-t) :=
    mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℝ).neg_mem (mem_algebraicClosure_iff.mpr h))
  have alg : ∀ i j, IsAlgebraic ℚ (sample a b i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact x | exact y | exact z | exact neg x | exact neg y | exact isAlgebraic_zero
  exact ⟨(replays_iff _ _).mpr ⟨(ordered_sample fit).1,alg_table alg⟩,alg⟩

theorem unattained {f : Map4 → ℝ} {L δ : ℝ} (scale : 0 < L) (lo : L ≤ δ)
    (hi : δ < 2*L) (gain : Gain f L)
    (bound : ∀ p q, Realizes rows p → Realizes rows q →
      2*δ/L < |major p - major q| → 2*δ ≤ |f p - f q|) :
    ∃ p q, Replays rows p ∧ Replays rows q ∧ f p = f q ∧ ¬ Related ringGroup p q := by
  let r := 2*δ/L
  have broad : 2 ≤ r := (le_div_iff₀ scale).mpr (by linarith only [lo])
  have small : r < 4 := (div_lt_iff₀ scale).mpr (by linarith only [hi])
  have eq : L*r = 2*δ := mul_div_cancel₀ _ scale.ne'
  have rule : ∀ p q, Realizes rows p → Realizes rows q →
      r < |major p - major q| → L*r ≤ |f p - f q| := by
    rw [eq]
    exact bound
  obtain ⟨a,ha,top⟩ := exists_rat_btwn (sub_pos.mpr small)
  let b := a/2
  have hb : 0 < (b:ℝ) := by unfold b; push_cast; positivity
  have ba : (b:ℝ) < a := by unfold b; push_cast; linarith only [ha]
  have u : Ordered a b := ⟨hb,ba.le,by linarith only [ba,top,broad]⟩
  have v : Ordered a a := ⟨ha,le_rfl,by linarith only [top,broad]⟩
  refine ⟨_,_,(rational_sample u).1,(rational_sample v).1,
    collapsed_slice scale broad gain rule (by linarith only [top]) hb ba.le ha le_rfl,?_⟩
  intro rel
  have e := (sorted_of_related rel).2
  rw [(ordered_sample u).2.2,(ordered_sample v).2.2] at e
  exact ba.ne e

assert_kernel_only rational_sample
assert_kernel_only unattained

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
