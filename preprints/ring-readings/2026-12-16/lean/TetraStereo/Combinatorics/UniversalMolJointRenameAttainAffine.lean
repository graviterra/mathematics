import TetraStereo.Combinatorics.UniversalMolJointRenameAttainRigidity

/-!
# Uniqueness of the optimizer on the sorted sample family

On the full ordered region the reading must be the major squared
diagonal times the signed maximum gain, plus a constant. Overlapping
intervals of saturation force one common sign.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename

private theorem exact_line {g : ℝ → ℝ} {L r : ℝ}
    (scale : 0 < L) (plateau : 2 ≤ r) (small : r < 4)
    (control : ∀ a b, 0 < a → a < 4 → 0 < b → b < 4 →
      |g a - g b| ≤ L * |a-b|)
    (sat : ∀ a, 0 < a → a+r < 4 → L*r ≤ |g a - g (a+r)|) :
    ∃ k c, |k| = L ∧ ∀ x, 0 < x → x < 4 → g x = k*x+c := by
  have pos : 0 < r := by linarith
  have eq (a : ℝ) (ha : 0 < a) (h : a+r < 4) : |g a - g (a+r)| = L*r := by
    have e := control a (a+r) ha (by linarith) (by linarith) h
    rw [show a-(a+r) = -r by ring,abs_neg,abs_of_pos pos] at e
    exact le_antisymm e (sat _ ha h)
  let b := (4-r)/2
  have hb : 0 < b := by unfold b; linarith
  have top : b+r < 4 := by unfold b; linarith
  have sign (a : ℝ) (ha : 0 < a) (h : a+r < 4) :
      g a - g (a+r) = g b - g (b+r) := by
    rcases abs_eq_abs.mp ((eq a ha h).trans (eq b hb top).symm) with e|e
    · exact e
    have x := control a b ha (by linarith) hb (by linarith)
    have y := control (a+r) (b+r) (by linarith) h (by linarith) top
    rw [add_sub_add_right_eq_sub] at y
    have diff : |a-b| < r := by rw [abs_lt]; constructor <;> linarith
    have less := mul_lt_mul_of_pos_left diff scale
    obtain ⟨x₁,x₂⟩ := abs_lt.mp (x.trans_lt less)
    obtain ⟨y₁,y₂⟩ := abs_lt.mp (y.trans_lt less)
    exact ((eq a ha h).not_lt (abs_lt.mpr ⟨by linarith,by linarith⟩)).elim
  have piece (a u : ℝ) (ha : 0 < a) (h : a+r < 4) (l : a ≤ u) (t : u ≤ a+r) :
      |g a - g u| ≤ L*(u-a) ∧ |g u - g (a+r)| ≤ L*(a+r-u) := by
    have x := control a u ha (by linarith) (by linarith) (by linarith)
    have y := control u (a+r) (by linarith) (by linarith) (by linarith) h
    rw [abs_sub_comm a,abs_of_nonneg (sub_nonneg.mpr l)] at x
    rw [abs_sub_comm u,abs_of_nonneg (sub_nonneg.mpr t)] at y
    exact ⟨x,y⟩
  have linear (k : ℝ) (abs : |k| = L) (sg : g b - g (b+r) = -(k*r)) :
      ∀ x, 0 < x → x < 4 → g x = k*x+(g 2-k*2) := by
    intro x hx xt
    let a := x*(4-r)/4
    have ha : 0 < a := by unfold a; have := sub_pos.mpr small; positivity
    have topa : a+r < 4 := by
      unfold a
      linarith only [mul_pos (sub_pos.mpr xt) (sub_pos.mpr small)]
    have l : a ≤ x := by unfold a; linarith only [mul_pos hx pos]
    have t : x ≤ a+r := by unfold a; linarith only [mul_pos (sub_pos.mpr xt) pos]
    obtain ⟨m,n⟩ := piece a x ha topa l t
    obtain ⟨p,q⟩ := piece a 2 ha topa (by linarith) (by linarith)
    have e := (sign a ha topa).trans sg
    obtain ⟨m₁,m₂⟩ := abs_le.mp m
    obtain ⟨n₁,n₂⟩ := abs_le.mp n
    obtain ⟨p₁,p₂⟩ := abs_le.mp p
    obtain ⟨q₁,q₂⟩ := abs_le.mp q
    rcases le_total 0 k with hk|hk
    · rw [abs_of_nonneg hk] at abs
      subst k
      linarith only [e,m₁,n₁,p₁,q₁]
    rw [abs_of_nonpos hk] at abs
    subst L
    linarith only [e,m₂,n₂,p₂,q₂]
  have e := eq b hb top
  rcases le_total 0 (g b - g (b+r)) with h|h
  · rw [abs_of_nonneg h] at e
    exact ⟨-L,_,by rw [abs_neg,abs_of_pos scale],linear (-L)
      (by rw [abs_neg,abs_of_pos scale]) (by rw [e,neg_mul,neg_neg])⟩
  rw [abs_of_nonpos h] at e
  exact ⟨L,_,abs_of_pos scale,linear L (abs_of_pos scale) (by linarith)⟩

theorem affine_sample {f : Map4 → ℝ} {L r : ℝ}
    (scale : 0 < L) (plateau : 2 ≤ r) (small : r < 4) (gain : Gain f L)
    (bound : ∀ p q, Realizes rows p → Realizes rows q →
      r < |major p - major q| → L*r ≤ |f p - f q|) :
    ∃ k c, |k| = L ∧ ∀ x y, Ordered x y → f (sample x y) = k*x+c := by
  let g := fun x => f (sample x (min x (4-x)))
  have fits (x : ℝ) (h : 0 < x) (t : x < 4) : Ordered x (min x (4-x)) :=
    ⟨lt_min h (sub_pos.mpr t),min_le_left _ _,by linarith only [min_le_right x (4-x)]⟩
  have eq (x y : ℝ) (h : Ordered x y) : f (sample x y) = g x :=
    all_slices scale plateau small gain bound h
      (fits _ (h.1.trans_le h.2.1) (by linarith only [h.1,h.2.2]))
  have control (a b : ℝ) (ha : 0 < a) (ta : a < 4) (hb : 0 < b) (tb : b < 4) :
      |g a - g b| ≤ L * |a-b| := by
    let m := min (min a (4-a)) (min b (4-b))
    have pos : 0 < m := lt_min (fits a ha ta).1 (fits b hb tb).1
    obtain ⟨x,y⟩ := le_min_iff.mp (show m ≤ min a (4-a) from min_le_left _ _)
    obtain ⟨u,v⟩ := le_min_iff.mp (show m ≤ min b (4-b) from min_le_right _ _)
    rw [← eq a m ⟨pos,x,by linarith⟩,← eq b m ⟨pos,u,by linarith⟩]
    have p := gain a m b m ⟨ha,pos,by linarith⟩ ⟨hb,pos,by linarith⟩
    rwa [sub_self,abs_zero,max_eq_left (abs_nonneg _)] at p
  have sat (a : ℝ) (ha : 0 < a) (t : a+r < 4) : L*r ≤ |g a - g (a+r)| := by
    have d : 0 < 4-a-r := by linarith
    rw [← eq a a ⟨ha,le_rfl,by linarith⟩,
      ← eq (a+r) (4-a-r) ⟨d,by linarith,by linarith⟩]
    exact saturated_boundary scale plateau gain bound ha d (by ring)
  obtain ⟨k,c,e,h⟩ := exact_line scale plateau small control sat
  exact ⟨k,c,e,fun x y u => (eq x y u).trans
    (h _ (u.1.trans_le u.2.1) (by linarith only [u.1,u.2.2]))⟩

assert_kernel_only affine_sample
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
