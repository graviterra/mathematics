import TetraStereo.Combinatorics.UniversalMolJointRenameCollisionFour

/-!
# Exact collisions of arbitrarily large width below two

Even restricting both poses to algebraic coordinates, the lower bound
on worst-case ambiguity of the sorted squared diagonals is two. The
definability condition concerns equality of readings only. A second
rational formula checks the gap in geometry.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Collision
open HexagonStrip HexagonCage Universal Identify Moment Source.Four Source.Four.Fold

variable {α : Type}

def beyond (r : ℚ) (a b c d : Expr α) : Formula α :=
  let step (x y : Expr α) := Formula.lt (.rat r) (x-y)
  .or (.or (.and (step a c) (step a d)) (.and (step b c) (step b d)))
    (.and (.or (step a c) (step a d)) (.or (step b c) (step b d)))

private theorem maxR (x y r : ℝ) : r + max x y = max (r+x) (r+y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (add_le_add_right h _)]
  rw [max_eq_left h,max_eq_left (add_le_add_right h _)]

private theorem minR (x y r : ℝ) : r + min x y = min (r+x) (r+y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (add_le_add_right h _)]
  rw [min_eq_right h,min_eq_right (add_le_add_right h _)]

theorem beyond_iff (r : ℚ) (a b c d : Expr α) (x : α → ℝ) :
    (beyond r a b c d).Holds x ↔
      (r:ℝ) < max (a.eval x) (b.eval x) - max (c.eval x) (d.eval x) ∨
      (r:ℝ) < min (a.eval x) (b.eval x) - min (c.eval x) (d.eval x) := by
  simp only [beyond,Formula.Holds,Expr.eval,lt_sub_iff_add_lt,maxR,minR]
  rw [lt_max_iff,lt_min_iff,max_lt_iff,max_lt_iff,min_lt_iff,min_lt_iff]

def cut (r : ℚ) : Formula (Twin (Fin 4)) :=
  let a := feature (n := 4) (.inl (0,2))
  let b := feature (n := 4) (.inl (1,3))
  .or (beyond r (a.rename Sum.inl) (b.rename Sum.inl) (a.rename Sum.inr) (b.rename Sum.inr))
    (beyond r (a.rename Sum.inr) (b.rename Sum.inr) (a.rename Sum.inl) (b.rename Sum.inl))

def Gap (r : ℝ) (p q : Map4) :=
  r < |major p - major q| ∨ r < |minor p - minor q|

theorem cut_iff (r : ℚ) (p q : Map4) : (cut r).Holds (joined p q) ↔ Gap r p q := by
  simp only [cut,Formula.Holds,beyond_iff,Expr.eval_rename,joined,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,feature_eval,decode_encode]
  change ((r:ℝ) < major p - major q ∨ (r:ℝ) < minor p - minor q) ∨
    ((r:ℝ) < major q - major p ∨ (r:ℝ) < minor q - minor p) ↔ _
  unfold Gap
  simp only [← not_le,abs_sub_le_iff]
  tauto

variable {f : Map4 → ℝ}

theorem near_two (cont : ContinuousOn f (Realizes rows)) (rule : Definable rows f)
    {r : ℝ} (lt : r < 2) :
    ∃ p q, Replays rows p ∧ Replays rows q ∧ Algebraic p ∧ Algebraic q ∧
      f p = f q ∧ ¬ Related ringGroup p q ∧ Gap r p q := by
  obtain ⟨s,rs,st⟩ := exists_rat_btwn (max_lt lt (by norm_num : (0:ℝ) < 2))
  have bad : ¬ Ambiguity f 0 s := fun h => st.not_ge (lower_bound cont h le_rfl)
  unfold Ambiguity at bad
  push Not at bad
  obtain ⟨p,q,hp,hq,close,fail⟩ := bad
  have gap : Gap s p q := by
    by_contra no
    unfold Gap at no
    push Not at no
    exact (fail no.1).not_ge no.2
  have equal := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using close : |f p - f q| ≤ 0))
  obtain ⟨g,hg⟩ := rule
  obtain ⟨_,u,v,_,_,a,b,hu,hv,hit⟩ :=
    replay rows (g.and (cut s)) hp hq ⟨(hg _ _ hp hq).mpr equal,(cut_iff s p q).mpr gap⟩
  have far := (cut_iff s u v).mp hit.2
  refine ⟨u,v,hu,hv,a,b,(hg _ _ ((replays_iff _ _).mp hu).1
    ((replays_iff _ _).mp hv).1).mp hit.1,?_,?_⟩
  · intro related
    obtain ⟨m,n⟩ := sorted_of_related related
    have pos := (le_max_right _ _).trans_lt rs
    simp [Gap,m,n,pos.not_gt] at far
  have lt' := (le_max_left _ _).trans_lt rs
  exact far.imp (lt_trans lt') (lt_trans lt')

assert_kernel_only beyond_iff
assert_kernel_only cut_iff
assert_kernel_only near_two
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Collision
