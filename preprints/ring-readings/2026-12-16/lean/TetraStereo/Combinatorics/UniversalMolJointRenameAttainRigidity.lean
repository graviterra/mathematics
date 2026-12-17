import TetraStereo.Combinatorics.UniversalMolJointRenameAttainLock

/-!
# Every short diagonal is lost at optimal gain

A saturated pair on opposite sides of the ordered triangle forces
equality along every shortest path between them in the maximum metric.
For each major diagonal x, choose a = x(4-r)/4 and join (a,a) to
(a+r,4-a-r). Every allowed value of the minor diagonal at x lies on
such a shortest path. Hence the gain and separation hypotheses force
the same scalar on that entire slice, including flat rings.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename

variable {f : Map4 → ℝ} {L r : ℝ}

private theorem feasible_ordered {a b : ℝ} (h : Ordered a b) : Feasible a b :=
  ⟨h.1.trans_le h.2.1,h.1,h.2.2⟩

theorem saturated_boundary (scale : 0 < L) (plateau : 2 ≤ r) (gain : Gain f L)
    (bound : ∀ p q, Realizes rows p → Realizes rows q →
      r < |major p - major q| → L*r ≤ |f p - f q|)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (sum : a+r+d = 4) :
    L*r ≤ |f (sample a a) - f (sample (a+r) d)| := by
  have low : Ordered a a := ⟨ha,le_rfl,by linarith⟩
  have high : Ordered (a+r) d := ⟨hd,by linarith,by linarith⟩
  by_contra! lt
  obtain ⟨e,ep,el⟩ := exists_between (lt_min hd (div_pos (sub_pos.mpr lt) scale))
  obtain ⟨space,small⟩ := lt_min_iff.mp el
  have extra : Ordered (a+r+e) (d-e) :=
    ⟨sub_pos.mpr space,by linarith only [high.2.1,ep],by linarith only [sum]⟩
  obtain ⟨x,m,_⟩ := ordered_sample low
  obtain ⟨y,n,_⟩ := ordered_sample extra
  have far := bound _ _ x y (by
    rw [m,n,abs_of_nonpos (by linarith only [plateau,ep] : a-(a+r+e) ≤ 0)]
    linarith only [ep])
  have move := gain _ _ _ _ (feasible_ordered high) (feasible_ordered extra)
  rw [show a+r-(a+r+e) = -e by ring,show d-(d-e) = e by ring,abs_neg,max_self,
    abs_of_pos ep] at move
  have cost := far.trans (abs_sub_le _ (f (sample (a+r) d)) _)
  linarith only [cost,move,(lt_div_iff₀ scale).mp small]

private theorem pinned {a b x y u v : ℝ} (dist : u+v ≤ |a-b|)
    (ix : |a-x| ≤ u) (jx : |x-b| ≤ v) (iy : |a-y| ≤ u) (jy : |y-b| ≤ v) :
    x = y := by
  obtain ⟨i,j⟩ := abs_le.mp ix
  obtain ⟨k,l⟩ := abs_le.mp jx
  obtain ⟨m,n⟩ := abs_le.mp iy
  obtain ⟨p,q⟩ := abs_le.mp jy
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at dist
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at dist
  linarith

theorem all_slices (scale : 0 < L) (plateau : 2 ≤ r) (small : r < 4) (gain : Gain f L)
    (bound : ∀ p q, Realizes rows p → Realizes rows q →
      r < |major p - major q| → L*r ≤ |f p - f q|)
    {x y z : ℝ} (u : Ordered x y) (v : Ordered x z) :
    f (sample x y) = f (sample x z) := by
  let a := x * (4-r) / 4
  let d := (4-x) * (4-r) / 4
  have pos := u.1.trans_le u.2.1
  have top : 0 < 4-x := by linarith only [u.1,u.2.2]
  have space := sub_pos.mpr small
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  have sum : a+r+d = 4 := by unfold a d; ring
  have ax : 2*a ≤ x := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_left plateau pos.le]
  have dx : 2*d ≤ 4-x := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_left plateau top.le]
  have low : Ordered a a := ⟨ha,le_rfl,by linarith only [ax,top]⟩
  have high : Ordered (a+r) d := ⟨hd,by linarith only [dx,sum,pos],sum.le⟩
  have left (t : ℝ) (h : Ordered x t) :
      |f (sample a a) - f (sample x t)| ≤ L*(x-a) := by
    apply (gain _ _ _ _ (feasible_ordered low) (feasible_ordered h)).trans
    apply mul_le_mul_of_nonneg_left _ scale.le
    rw [max_le_iff,abs_le,abs_le]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [ha,ax,h.1,h.2.1]
  have right (t : ℝ) (h : Ordered x t) :
      |f (sample x t) - f (sample (a+r) d)| ≤ L*(a+r-x) := by
    apply (gain _ _ _ _ (feasible_ordered h) (feasible_ordered high)).trans
    apply mul_le_mul_of_nonneg_left _ scale.le
    rw [max_le_iff,abs_le,abs_le]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hd,dx,sum,h.1,h.2.2]
  exact pinned (by rw [show L*(x-a)+L*(a+r-x) = L*r by ring]
                   exact saturated_boundary scale plateau gain bound ha hd sum)
    (left _ u) (right _ u) (left _ v) (right _ v)

assert_kernel_only saturated_boundary
assert_kernel_only all_slices

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
