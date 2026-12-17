import TetraStereo.Combinatorics.UniversalMolJointSquareFoldNoise

/-!
# Equality in the noisy bound forces a whole region of lost information

Write r for the required separation in the longer squared diagonal. If
every separation above r costs at least Lr in the signal, the gain bound
forces exact equality at separation r whenever the upper end can still
move. For r at least two this collapses every vertical segment at a fixed
major diagonal a with a + r < 4. The argument needs only the gain bound
on the sample family.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename

variable {f : Map4 → ℝ} {L r : ℝ}

private theorem toFeasible {a b : ℝ} (h : Ordered a b) : Feasible a b :=
  ⟨h.1.trans_le h.2.1,h.1,h.2.2⟩

theorem saturated_step (scale : 0 < L) (gain : Gain f L)
    (bound : ∀ p q, Realizes rows p → Realizes rows q →
      r < |major p - major q| → L*r ≤ |f p - f q|)
    {a b d : ℝ} (low : Ordered a b) (high : Ordered (a+r) d)
    (slack : a+r+d < 4) (dy : |b-d| ≤ r) :
    |f (sample a b) - f (sample (a+r) d)| = L*r := by
  have pos := (abs_nonneg _).trans dy
  apply le_antisymm
  · have g := gain _ _ _ _ (toFeasible low) (toFeasible high)
    rw [show a-(a+r) = -r by ring,abs_neg,abs_of_nonneg pos,max_eq_left dy] at g
    exact g
  by_contra! lt
  obtain ⟨e,ep,el⟩ := exists_between (lt_min (sub_pos.mpr slack)
    (div_pos (sub_pos.mpr lt) scale))
  obtain ⟨space,small⟩ := lt_min_iff.mp el
  have extra : Ordered (a+r+e) d :=
    ⟨high.1,high.2.1.trans (by linarith only [ep]),by linarith only [space]⟩
  obtain ⟨x,m,_⟩ := ordered_sample low
  obtain ⟨y,n,_⟩ := ordered_sample extra
  have far := bound _ _ x y (by
    rw [m,n,abs_of_nonpos (by linarith only [pos,ep] : a-(a+r+e) ≤ 0)]
    linarith only [ep])
  have move := gain _ _ _ _ (toFeasible high) (toFeasible extra)
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg _),
    show a+r-(a+r+e) = -e by ring,abs_neg,abs_of_pos ep] at move
  have cost := far.trans (abs_sub_le _ (f (sample (a+r) d)) _)
  linarith only [cost,move,(lt_div_iff₀ scale).mp small]

/-- The entire short-diagonal choice disappears at each such a. -/
theorem collapsed_slice (scale : 0 < L) (plateau : 2 ≤ r) (gain : Gain f L)
    (bound : ∀ p q, Realizes rows p → Realizes rows q →
      r < |major p - major q| → L*r ≤ |f p - f q|)
    {a b c : ℝ} (slack : a+r < 4) (hb : 0 < b) (ba : b ≤ a)
    (hc : 0 < c) (ca : c ≤ a) : f (sample a b) = f (sample a c) := by
  have ha := hb.trans_le ba
  obtain ⟨d,hd,small⟩ := exists_between (lt_min ha (sub_pos.mpr slack))
  obtain ⟨da,space⟩ := lt_min_iff.mp small
  have u : Ordered a b := ⟨hb,ba,by linarith only [ba,slack,plateau]⟩
  have v : Ordered a c := ⟨hc,ca,by linarith only [ca,slack,plateau]⟩
  have w : Ordered (a+r) d := ⟨hd,by linarith only [da,plateau],by linarith only [space]⟩
  have near (t : ℝ) (ht : 0 < t) (ta : t ≤ a) : |t-d| ≤ r := by
    rw [abs_le]
    constructor <;> linarith only [ht,ta,da,hd,slack,plateau]
  have x := saturated_step scale gain bound u w (by linarith only [space]) (near b hb ba)
  have y := saturated_step scale gain bound v w (by linarith only [space]) (near c hc ca)
  rcases abs_eq_abs.mp (x.trans y.symm) with same|opp
  · exact sub_left_inj.mp same
  have g := gain _ _ _ _ (toFeasible u) (toFeasible v)
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)] at g
  have small : |b-c| < r := by
    rw [abs_lt]
    constructor <;> linarith only [hb,ba,hc,ca,slack,plateau]
  have far := g.trans_lt (mul_lt_mul_of_pos_left small scale)
  rw [show f (sample a b) - f (sample a c) =
    2 * (f (sample a b) - f (sample (a+r) d)) by linarith only [opp],
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),x] at far
  linarith only [far,mul_pos scale (show 0 < r by linarith only [plateau])]

assert_kernel_only saturated_step
assert_kernel_only collapsed_slice

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
