import TetraStereo.Combinatorics.UniversalMolJointSquareFoldWidth
import TetraStereo.Combinatorics.UniversalMolJointTriadWidthOptimal

/-!
# A noise plateau created by forgetting the order of the diagonals

Use the same error and calibration for labelled and unlabelled losses.
On the sample family alone the change of the reading is bounded by L
times the maximum change of the two squared diagonals. Elsewhere the
lower bounds require only continuity. Both optimizers are globally
continuous and have the gain bound on every valid placement.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename

def Gain (f : Map4 → ℝ) (L : ℝ) :=
  ∀ a b c d, Feasible a b → Feasible c d →
    |f (sample a b) - f (sample c d)| ≤ L*max |a-c| |b-d|

variable {f : Map4 → ℝ} {L δ r : ℝ}

theorem Gain.planar_bound (h : Gain f L) : Calibrated f L := by
  intro s lo hi
  have h1 : Feasible (2+s) (2-s) := ⟨by linarith,by linarith,by linarith⟩
  have h2 : Feasible (2+ -s) (2- -s) := ⟨by linarith,by linarith,by linarith⟩
  apply (h _ _ _ _ h1 h2).trans
  rw [abs_of_nonneg (by linarith : 0 ≤ (2+s) - (2+ -s)),
    abs_of_nonpos (by linarith : (2-s) - (2- -s) ≤ 0),
    max_eq_left (by linarith : -((2-s) - (2- -s)) ≤ (2+s) - (2+ -s))]
  exact le_of_eq (by ring)

theorem gain_contrast (scale : 0 < L) : Gain (contrast L) L := by
  intro a b c d h k
  obtain ⟨_,u,v⟩ := sample_spec h
  obtain ⟨_,x,y⟩ := sample_spec k
  rw [contrast,contrast,u,v,x,y,← mul_sub,abs_mul,abs_of_pos (half_pos scale)]
  have b1 := abs_le.mp (le_max_left |a-c| |b-d|)
  have b2 := abs_le.mp (le_max_right |a-c| |b-d|)
  have t : |(a-b)-(c-d)| ≤ 2*max |a-c| |b-d| := by
    rw [abs_le]
    constructor <;> linarith
  linarith only [mul_le_mul_of_nonneg_left t scale.le]

theorem labelled (scale : 0 < L) (pos : 0 ≤ δ) :
    (∃ f, ContinuousOn f (Realizes rows) ∧ Gain f L ∧ Noisy f δ r) ↔
      min 4 (2+2*δ/L) ≤ r := by
  refine ⟨fun ⟨_,c,g,b⟩ => bottleneck c b pos g.planar_bound scale,fun le => ?_⟩
  refine ⟨contrast L,contrast_continuous L,gain_contrast scale,?_⟩
  intro p q hp hq close
  obtain ⟨a,b⟩ := contrast_bound δ scale p q hp hq close
  exact ⟨a.trans le,b.trans le⟩

noncomputable def longest (L : ℝ) (p : Map4) := L * major p

theorem longest_invariant {p q : Map4} (h : Related ringGroup p q) :
    longest L p = longest L q :=
  congrArg (L * ·) (sorted_of_related h).1

theorem longest_continuous (L : ℝ) : Continuous (longest L) := by
  unfold longest major A B
  fun_prop

theorem gain_longest (scale : 0 < L) : Gain (longest L) L := by
  intro a b c d h k
  obtain ⟨_,u,v⟩ := sample_spec h
  obtain ⟨_,x,y⟩ := sample_spec k
  rw [longest,longest,major,major,u,v,x,y,← mul_sub,abs_mul,abs_of_pos scale]
  apply mul_le_mul_of_nonneg_left _ scale.le
  have b1 := abs_le.mp (le_max_left |a-c| |b-d|)
  have b2 := abs_le.mp (le_max_right |a-c| |b-d|)
  rw [abs_le]
  rcases le_total a b with t|t <;> rcases le_total c d with s|s <;>
    simp only [max_eq_right t,max_eq_left t,max_eq_right s,max_eq_left s] <;>
    constructor <;> linarith

theorem longest_bound (δ : ℝ) (scale : 0 < L) :
    Ambiguity (longest L) δ (min 4 (max 2 (2*δ/L))) := by
  intro p q hp hq close
  obtain ⟨a,b,c⟩ := (sorted_range _ _).mp ⟨p,hp,rfl,rfl⟩
  obtain ⟨u,v,w⟩ := (sorted_range _ _).mp ⟨q,hq,rfl,rfl⟩
  have hi : |major p - major q| ≤ 2*δ/L := by
    rw [longest,longest,← mul_sub,abs_mul,abs_of_pos scale,mul_comm] at close
    exact (le_div_iff₀ scale).mpr close
  refine ⟨le_min ?_ (hi.trans (le_max_right _ _)),le_min ?_ (le_max_of_le_left ?_)⟩
  all_goals rw [abs_le]; constructor <;> linarith only [a,b,c,u,v,w]

theorem floor (cont : ContinuousOn f (Realizes rows)) (bound : Ambiguity f δ r)
    (pos : 0 ≤ δ) (gain : Gain f L) (scale : 0 < L) :
    min 4 (max 2 (2*δ/L)) ≤ r := by
  have low := lower_bound cont bound pos
  by_contra! small
  obtain ⟨four,lt⟩ := lt_min_iff.mp small
  have up := (lt_max_iff.mp lt).resolve_left (not_lt.mpr low)
  obtain ⟨t,bot,top⟩ := exists_between (lt_min four up)
  obtain ⟨t4,tδ⟩ := lt_min_iff.mp top
  have h : Ordered (2+t/2) (2-t/2) := ⟨by linarith,by linarith,by linarith⟩
  have k : Ordered (2-t/2) (2-t/2) := ⟨h.1,le_rfl,by linarith⟩
  have g := gain _ _ _ _ (show Feasible (2+t/2) (2-t/2) from
    ⟨h.1.trans_le h.2.1,h.1,h.2.2⟩) (show Feasible (2-t/2) (2-t/2) from ⟨k.1,k.1,k.2.2⟩)
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),
    abs_of_nonneg (by linarith : 0 ≤ (2+t/2) - (2-t/2))] at g
  obtain ⟨u,a,_⟩ := ordered_sample h
  obtain ⟨v,b,_⟩ := ordered_sample k
  have gap := (bound _ _ u v (g.trans (by linarith only [(lt_div_iff₀ scale).mp tδ]))).1
  linarith only [a,b,bot,(abs_le.mp gap).2]

theorem unlabelled (scale : 0 < L) (pos : 0 ≤ δ) :
    (∃ f, ContinuousOn f (Realizes rows) ∧ Gain f L ∧ Ambiguity f δ r) ↔
      min 4 (max 2 (2*δ/L)) ≤ r := by
  refine ⟨fun ⟨_,c,g,b⟩ => floor c b pos g scale,fun le => ?_⟩
  refine ⟨longest L,(longest_continuous L).continuousOn,gain_longest scale,?_⟩
  intro p q hp hq close
  obtain ⟨a,b⟩ := longest_bound δ scale p q hp hq close
  exact ⟨a.trans le,b.trans le⟩

theorem plateau (scale : 0 < L) (pos : 0 ≤ δ) (small : δ ≤ L) :
    (∃ f, ContinuousOn f (Realizes rows) ∧ Gain f L ∧ Ambiguity f δ r) ↔ 2 ≤ r := by
  rw [unlabelled scale pos,max_eq_left ((div_le_iff₀ scale).mpr (by linarith)),
    min_eq_right (by norm_num : (2:ℝ) ≤ 4)]

assert_kernel_only labelled
assert_kernel_only longest_invariant
assert_kernel_only longest_bound
assert_kernel_only floor
assert_kernel_only unlabelled
assert_kernel_only plateau

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
