import TetraStereo.Combinatorics.UniversalMolJointSquareObstruction

/-!
# Halving an angle in the square

The first quadrant carries one half of the upper semicircle of a square
at each radius. Reflection gives the other half, with antipodal values
at the seam. This construction preserves radius and identifies no two
distinct parameters even after identifying opposite outputs.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square.Half
open Set

noncomputable def arm (x y : ℝ) := max x (max (y/2) (min y (y+x/2)))

private theorem positive {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    arm x y = max x y ∧ arm (-x) y = max (y/2) (y-x/2) := by
  unfold arm
  rw [min_eq_left (by linarith : y ≤ y+x/2),max_eq_right (by linarith : y/2 ≤ y),
    min_eq_right (by linarith : y + -x/2 ≤ y),max_eq_right (by
      apply le_max_of_le_left; linarith : -x ≤ max (y/2) (y + -x/2))]
  rw [show y + -x/2 = y-x/2 by ring]
  exact ⟨rfl,rfl⟩

private theorem section_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let u := arm x y
    let v := arm (-x) y
    0 ≤ v ∧ v ≤ u ∧ u = max x y ∧ min u (2*(u-v)) = x ∧ min u (2*v) = y := by
  dsimp only
  rw [(positive hx hy).1,(positive hx hy).2]
  rcases le_total x y with e|e
  · rw [max_eq_right e,max_eq_right (by linarith : y/2 ≤ y-x/2),
      min_eq_right (by linarith : 2*(y-(y-x/2)) ≤ y),
      min_eq_left (by linarith : y ≤ 2*(y-x/2))]
    exact ⟨by linarith,by linarith,rfl,by ring,rfl⟩
  rw [max_eq_left e,max_eq_left (by linarith : y-x/2 ≤ y/2),
    min_eq_left (by linarith : x ≤ 2*(x-y/2)),
    min_eq_right (by linarith : 2*(y/2) ≤ x)]
  exact ⟨by linarith,by linarith,rfl,rfl,by ring⟩

noncomputable def back (u v : ℝ) :=
  (min u (2*(u-v)) - min v (2*(v-u)) + 2*(v-u),min (max u v) (2*min u v))

private theorem spec (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    let u := arm x y
    let v := arm (-x) y
    0 ≤ u ∧ 0 ≤ v ∧ max u v = max |x| y ∧ back u v = (x,y) := by
  dsimp only
  unfold back
  rcases le_total 0 x with h|h
  · obtain ⟨v,e,m,a,b⟩ := section_pos h hy
    rw [abs_of_nonneg h,max_eq_left e,min_eq_right e,
      min_eq_right (by linarith : 2*(arm (-x) y-arm x y) ≤ arm (-x) y)]
    exact ⟨v.trans e,v,m,Prod.ext (by dsimp; linarith only [a]) b⟩
  have s := section_pos (neg_nonneg.mpr h) hy
  simp only [neg_neg] at s
  obtain ⟨v,e,m,a,b⟩ := s
  rw [abs_of_nonpos h,max_eq_right e,min_eq_left e,
    min_eq_right (by linarith : 2*(arm x y-arm (-x) y) ≤ arm x y)]
  exact ⟨v,v.trans e,m,Prod.ext (by dsimp; linarith only [a]) b⟩

noncomputable def upper (z : Point) : Point := (arm z.1 |z.2|,arm (-z.1) |z.2|)
noncomputable def lower (z : Point) : Point := ((upper z).1,-(upper z).2)
noncomputable def lift (z : Point) := if 0 ≤ z.2 then upper z else lower z

theorem upper_size (z : Point) : size (upper z) = size z := by
  obtain ⟨a,b,e,_⟩ := spec z.1 (abs_nonneg z.2)
  simp only [size,upper,abs_of_nonneg a,abs_of_nonneg b,e]

theorem lower_size (z : Point) : size (lower z) = size z := by
  simpa [size,lower] using upper_size z

theorem lift_size (z : Point) : size (lift z) = size z := by
  unfold lift
  split
  · exact upper_size _
  exact lower_size _

theorem reflected (x y : ℝ) :
    lift (x,-y) = ((lift (x,y)).1,-(lift (x,y)).2) ∨ y = 0 := by
  rcases lt_trichotomy y 0 with h|h|h
  · left
    simp [lift,lower,upper,not_le.mpr h,(neg_pos.mpr h).le]
  · exact .inr h
  left
  simp [lift,lower,upper,h.le,not_le.mpr (neg_lt_zero.mpr h)]

theorem read (z : Point) : back |(lift z).1| |(lift z).2| = (z.1,|z.2|) := by
  obtain ⟨a,b,_,e⟩ := spec z.1 (abs_nonneg z.2)
  unfold lift
  split <;> simp only [lower,upper,abs_neg,abs_of_nonneg a,abs_of_nonneg b,e]

theorem separate (x y : Point) (e : lift x = lift y ∨ lift x = -lift y) : x = y := by
  have h : (x.1,|x.2|) = (y.1,|y.2|) := by
    rw [← read x,← read y]
    rcases e with e|e <;> simp [e]
  obtain ⟨a,b⟩ := Prod.mk.inj h
  rcases abs_eq_abs.mp b with d|d
  · exact Prod.ext a d
  have eq : x = (y.1,-y.2) := Prod.ext a d
  rw [eq] at e ⊢
  rcases reflected y.1 y.2 with m|z
  · rw [m] at e
    rcases e with e|e
    · have z : (lift y).2 = 0 := by linarith only [show -(lift y).2 = (lift y).2 from congrArg Prod.snd e]
      have t := congrArg Prod.snd (read y)
      simp only [back,z,abs_zero,min_eq_right (abs_nonneg (lift y).1),max_eq_left (abs_nonneg (lift y).1),
        mul_zero] at t
      have u := abs_eq_zero.mp t.symm
      exact Prod.ext rfl (show -y.2 = y.2 by rw [u,neg_zero])
    have z : (lift y).1 = 0 := by linarith only [show (lift y).1 = -(lift y).1 from congrArg Prod.fst e]
    have t := congrArg Prod.snd (read y)
    simp only [back,z,abs_zero,min_eq_left (abs_nonneg (lift y).2),max_eq_right (abs_nonneg (lift y).2),mul_zero] at t
    rw [min_eq_right (abs_nonneg (lift y).2)] at t
    have u := abs_eq_zero.mp t.symm
    exact Prod.ext rfl (show -y.2 = y.2 by rw [u,neg_zero])
  exact Prod.ext rfl (show -y.2 = y.2 by rw [z,neg_zero])


theorem seam (x : ℝ) : upper (x,0) = lower (x,0) ∨ upper (x,0) = -lower (x,0) := by
  rcases le_total 0 x with h|h
  · have e : arm (-x) 0 = 0 := by
      rw [(positive h le_rfl).2]
      simp
      linarith
    exact .inl (Prod.ext rfl (show arm (-x) |(0:ℝ)| = -arm (-x) |(0:ℝ)| by simp [e]))
  have e : arm x 0 = 0 := by
    have m := (positive (neg_nonneg.mpr h) le_rfl).2
    rw [neg_neg, max_eq_left (by linarith : (0:ℝ)-(-x)/2 ≤ 0/2),zero_div] at m
    exact m
  exact .inr (Prod.ext (show arm x |(0:ℝ)| = -arm x |(0:ℝ)| by simp [e])
    (neg_neg _).symm)

theorem quotient (F : Point → ℂ) (c : ContinuousOn F box)
    (fold : ∀ x y : ℝ, max |x| |y| = 1 → F (x,y) = F (x,-y))
    (anti : ∀ z ∈ box, F z = F (-z)) :
    ¬ ∀ z ∈ core, ∀ w ∈ core, F z = F w → z = w ∨ z = -w := by
  intro inj
  apply obstruction (F ∘ lift)
  · have u : Continuous upper := by unfold upper arm; fun_prop
    have v : Continuous lower := u.fst.prodMk u.snd.neg
    have a : ContinuousOn (F ∘ upper) box :=
      c.comp u.continuousOn (fun z h => (mem_box _).mpr (by rw [upper_size]; exact (mem_box _).mp h))
    have b : ContinuousOn (F ∘ lower) box :=
      c.comp v.continuousOn (fun z h => (mem_box _).mpr (by rw [lower_size]; exact (mem_box _).mp h))
    have e (z : Point) (hz : z ∈ box) (y : z.2 = 0) : F (upper z) = F (lower z) := by
      obtain ⟨x,t⟩ := z
      change t = 0 at y
      subst t
      rcases seam x with s|s
      · rw [s]
      rw [s]
      exact (anti _ ((mem_box _).mpr (by rw [lower_size]; exact (mem_box _).mp hz))).symm
    have m := ContinuousOn.if (p := fun z : Point => 0 ≤ z.2)
      (fun z h => e z h.1 (Eq.symm (frontier_le_subset_eq continuous_const continuous_snd h.2)))
      (a.mono inter_subset_left) (b.mono inter_subset_left)
    simpa only [Function.comp_def,lift,apply_ite F] using m
  · intro x y h
    simp only [Function.comp_apply]
    rcases reflected x y with e|e
    · rw [e]
      exact fold _ _ ((lift_size (x,y)).trans h)
    rw [e,neg_zero]
  intro z hz w hw e
  have m : MapsTo lift core core :=
    fun t h => (mem_core _).mpr (by rw [lift_size]; exact (mem_core _).mp h)
  exact separate z w (inj _ (m hz) _ (m hw) e)

assert_kernel_only lift_size
assert_kernel_only separate
assert_kernel_only quotient

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square.Half
