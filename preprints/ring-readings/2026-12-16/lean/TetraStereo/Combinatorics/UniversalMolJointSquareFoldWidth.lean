import TetraStereo.Combinatorics.UniversalMolJointSquareFold

/-!
# Sharp one-reading ambiguity after all ring relabellings

Sorting the squared diagonals folds the feasible region onto the triangle
with vertices (0,0), (4,0), (2,2). Each vertex remains at least two
units from the opposite side in the maximum metric. The argument below
takes three interior or flat points approaching those vertices.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename Set

def Ordered (a b : ℝ) := 0 < b ∧ b ≤ a ∧ a + b ≤ 4

theorem ordered_sample {a b : ℝ} (h : Ordered a b) :
    Realizes rows (sample a b) ∧ major (sample a b) = a ∧ minor (sample a b) = b := by
  obtain ⟨ok,u,v⟩ := sample_spec (show Feasible a b from ⟨h.1.trans_le h.2.1,h.1,h.2.2⟩)
  exact ⟨ok,by rw [major,u,v,max_eq_left h.2.1],by rw [minor,u,v,min_eq_right h.2.1]⟩

def Ambiguity (f : Map4 → ℝ) (δ r : ℝ) :=
  ∀ p q, Realizes rows p → Realizes rows q → |f p - f q| ≤ 2*δ →
    |major p - major q| ≤ r ∧ |minor p - minor q| ≤ r

variable {f : Map4 → ℝ} {r δ : ℝ}

theorem segment (cont : ContinuousOn f (Realizes rows)) (bound : Ambiguity f δ r)
    (pos : 0 ≤ δ) {a b c d u v : ℝ} (h : Ordered a b) (k : Ordered c d) (l : Ordered u v)
    (mid : f (sample u v) ∈ uIcc (f (sample a b)) (f (sample c d))) :
    ∃ t ∈ Icc (0:ℝ) 1, |(1-t)*a+t*c-u| ≤ r ∧ |(1-t)*b+t*d-v| ≤ r := by
  let x := fun t : ℝ => (1-t)*a+t*c
  let y := fun t : ℝ => (1-t)*b+t*d
  have good (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Ordered (x t) (y t) := by
    obtain ⟨t0,t1⟩ := ht
    obtain ⟨hb,ba,ab⟩ := h
    obtain ⟨hd,dc,cd⟩ := k
    refine ⟨?_,add_le_add (mul_le_mul_of_nonneg_left ba (sub_nonneg.mpr t1))
      (mul_le_mul_of_nonneg_left dc t0),?_⟩
    · rcases t1.eq_or_lt with e|lt
      · simpa [y,e] using hd
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) hb) (mul_nonneg t0 hd.le)
    unfold x y
    linarith only [mul_le_mul_of_nonneg_left ab (sub_nonneg.mpr t1),
      mul_le_mul_of_nonneg_left cd t0]
  have g : ContinuousOn (fun t => f (sample (x t) (y t))) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact cont.comp (continuous_sample x y (by unfold x; fun_prop)
      (by unfold y; fun_prop)).continuousOn (fun t ht => (ordered_sample (good t ht)).1)
  have bet : f (sample u v) ∈ uIcc (f (sample (x 0) (y 0))) (f (sample (x 1) (y 1))) := by
    simpa [x,y] using mid
  obtain ⟨t,ht,e⟩ := intermediate_value_uIcc g bet
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨p,pa,pb⟩ := ordered_sample (good t ht)
  obtain ⟨q,qa,qb⟩ := ordered_sample l
  refine ⟨t,ht,?_⟩
  have close : |f (sample (x t) (y t)) - f (sample u v)| ≤ 2*δ := by
    change f (sample (x t) (y t)) = f (sample u v) at e
    rw [e,sub_self,abs_zero]
    positivity
  simpa only [pa,pb,qa,qb] using bound _ _ p q close

theorem lower_bound (cont : ContinuousOn f (Realizes rows)) (bound : Ambiguity f δ r)
    (pos : 0 ≤ δ) : 2 ≤ r := by
  have tip : Ordered 2 2 := by unfold Ordered; norm_num
  have hr : 0 ≤ r := by
    have h := (ordered_sample tip).1
    exact le_trans (abs_nonneg _) (bound _ _ h h (by rw [sub_self,abs_zero]; positivity)).1
  by_contra! lt
  let x := (2-r)/2
  have u : Ordered x x := ⟨by unfold x; linarith,le_rfl,by unfold x; linarith⟩
  have v : Ordered (4-x) x := ⟨u.1,by unfold x; linarith,by linarith⟩
  rcases middle (f (sample x x)) (f (sample (4-x) x)) (f (sample 2 2)) with m|m|m
  · obtain ⟨t,ht,p,_⟩ := segment cont bound pos v tip u m
    have e : 0 ≤ (1-t)*(2-x) :=
      mul_nonneg (sub_nonneg.mpr ht.2) (by unfold x; linarith)
    unfold x at p e
    linarith only [lt,e,(abs_le.mp p).2]
  · obtain ⟨t,ht,p,_⟩ := segment cont bound pos u tip v m
    have e : 0 ≤ (1-t)*(2-x) :=
      mul_nonneg (sub_nonneg.mpr ht.2) (by unfold x; linarith)
    unfold x at p e
    linarith only [lt,e,(abs_le.mp p).1]
  obtain ⟨t,_,_,q⟩ := segment cont bound pos u v tip m
  unfold x at q
  linarith only [lt,(abs_le.mp q).1]

/-- Even an encoder allowed to distinguish equivalent inputs cannot
avoid a collision between inequivalent strict cycles. -/
theorem no_scalar (cont : ContinuousOn f (Realizes rows)) :
    ¬ ∀ p q, Realizes rows p → Realizes rows q → f p = f q → Related ringGroup p q := by
  intro sep
  have bound : Ambiguity f 0 0 := by
    intro p q hp hq close
    have e := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using close : |f p - f q| ≤ 0))
    obtain ⟨a,b⟩ := sorted_of_related (sep _ _ hp hq e)
    simp [a,b]
  exact (by norm_num : ¬ (2:ℝ) ≤ 0) (lower_bound cont bound le_rfl)

theorem no_scalar_mirror (cont : ContinuousOn f (Realizes rows)) :
    ¬ ∀ p q, Realizes rows p → Realizes rows q → f p = f q → Related mirror p q :=
  fun sep => no_scalar cont (fun p q hp hq e => mirror_ring (sep p q hp hq e))

assert_kernel_only lower_bound
assert_kernel_only no_scalar
assert_kernel_only no_scalar_mirror

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
