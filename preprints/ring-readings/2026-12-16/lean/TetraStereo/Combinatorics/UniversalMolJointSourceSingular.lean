import TetraStereo.Combinatorics.UniversalMolJointSourceStrip

/-!
# A second continuous reading must distinguish the two approaches to a collision

Keep the optimal first reading A−B. The zero fiber contains a path of
pairwise inequivalent poses. Its two ends approach the same collision
up to proper motion. Thus no exact second scalar can extend continuously
to that collision with a single invariant value. This does not require
the second reading to be unbounded.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
open HexagonStrip HexagonCage Set

noncomputable def radius (t : ℝ) := Real.sqrt ((1-t^2)/2)
noncomputable def arc (t : ℝ) := frame (radius t) (radius t) t

theorem arc_continuous : Continuous arc := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro k
  change Continuous (fun t => arc t i k)
  have h : Continuous radius := by unfold radius; fun_prop
  fin_cases i <;> fin_cases k <;>
    first | exact h | exact h.neg | exact (show Continuous (fun t : ℝ => t) from continuous_id)
          | exact (show Continuous (fun _ : ℝ => (0 : ℝ)) from continuous_const)

theorem arc_spec {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    Realizes rows (arc t) ∧ A (arc t) = B (arc t) ∧ vol (arc t) = -(A (arc t))*t := by
  have pos : 0 < (1-t^2)/2 := by
    nlinarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  have e : radius t^2 = (1-t^2)/2 := Real.sq_sqrt pos.le
  have h : 0 < radius t := Real.sqrt_pos.mpr pos
  obtain ⟨fit,a,b⟩ := frame_fit (z := t) h h (by linarith only [e])
  refine ⟨fit,a.trans b.symm,?_⟩
  unfold A arc
  rw [volume_frame,a]
  ring

theorem arc_injective {s t : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) (ht : t ∈ Ioo (-1:ℝ) 1)
    (pr : Proper (arc s) (arc t)) : s = t := by
  obtain ⟨fit,_,u⟩ := arc_spec hs
  have v := (arc_spec ht).2.2
  have eq : A (arc s) = A (arc t) := ((sameShape_iff 0 _ _).mpr pr).1 0 2
  have eq' : vol (arc s) = vol (arc t) := ((sameShape_iff 0 _ _).mpr pr).2 1 2 3
  rw [u,v,← eq] at eq'
  exact mul_left_cancel₀ (neg_ne_zero.mpr (necessary fit).1.ne') eq'

theorem endpoints_proper : Proper (arc (-1)) (arc 1) := by
  have e : arc (-1) = -arc 1 := by
    funext i
    ext k
    fin_cases i <;> fin_cases k <;> norm_num [arc,radius,frame,Matrix.cons_val_two]
  have z (i : Fin 4) : arc 1 i 0 = 0 := by
    fin_cases i <;> norm_num [arc,radius,frame]
  rw [e]
  refine (sameShape_iff 0 _ _).mp ⟨Atlas.neg_distance _,fun i j k => ?_⟩
  rw [Atlas.volume_neg]
  simp [volumeAt,det,z]

theorem endpoints_collide : arc (-1) 0 = arc (-1) 2 ∧ arc (-1) 1 = arc (-1) 3 ∧
    arc 1 0 = arc 1 2 ∧ arc 1 1 = arc 1 3 := by
  norm_num [arc,radius,frame,Matrix.cons_val_two]
  exact ⟨rfl,rfl⟩

private theorem middle_hit {g : ℝ → ℝ} {a b : ℝ} (lt : a < b)
    (cont : ContinuousOn g (Icc a b)) (ne : g a ≠ g b) :
    ∃ t ∈ Ioo a b, g t = (g a+g b)/2 := by
  have between : (g a+g b)/2 ∈ uIcc (g a) (g b) := by
    rcases le_total (g a) (g b) with h|h
    · exact mem_uIcc_of_le (by linarith only [h]) (by linarith only [h])
    exact mem_uIcc_of_ge (by linarith only [h]) (by linarith only [h])
  rw [← uIcc_of_le lt.le] at cont
  obtain ⟨t,ht,e⟩ := intermediate_value_uIcc cont between
  rw [uIcc_of_le lt.le] at ht
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,e⟩
  · rintro rfl
    exact ne (by linarith only [e])
  rintro rfl
  exact ne (by linarith only [e])

theorem same_ends {g : ℝ → ℝ} (cont : ContinuousOn g (Icc (-1) 1)) (ends : g (-1) = g 1) :
    ∃ s ∈ Ioo (-1:ℝ) 1, ∃ t ∈ Ioo (-1:ℝ) 1, s < t ∧ g s = g t := by
  by_cases constant : ∀ m ∈ Ioo (-1:ℝ) 1, g m = g (-1)
  · exact ⟨0,by norm_num,1/2,by norm_num,by norm_num,
      (constant _ (by norm_num)).trans (constant _ (by norm_num)).symm⟩
  push Not at constant
  obtain ⟨m,⟨l,r⟩,ne⟩ := constant
  obtain ⟨s,⟨hs,ls⟩,e⟩ := middle_hit l (cont.mono (Icc_subset_Icc le_rfl r.le)) ne.symm
  obtain ⟨t,⟨rt,ht⟩,f⟩ := middle_hit r (cont.mono (Icc_subset_Icc l.le le_rfl))
    (fun eq => ne (eq.trans ends.symm))
  exact ⟨s,⟨hs,ls.trans r⟩,t,⟨l.trans rt,ht⟩,ls.trans rt,by linarith only [e,f,ends]⟩

/-- Continuity and agreement of endpoint values along this path alone
already preclude exact decoding. No invariance on the interior is used. -/
theorem obstruction {f : Map4 → ℝ} (cont : ContinuousOn (f ∘ arc) (Icc (-1) 1))
    (ends : f (arc (-1)) = f (arc 1)) :
    ∃ p q, Realizes rows p ∧ Realizes rows q ∧ A p = B p ∧ A q = B q ∧
      f p = f q ∧ ¬ Proper p q := by
  obtain ⟨s,hs,t,ht,lt,e⟩ := same_ends cont ends
  obtain ⟨p,a,_⟩ := arc_spec hs
  obtain ⟨q,b,_⟩ := arc_spec ht
  exact ⟨_,_,p,q,a,b,e,fun pr => lt.ne (arc_injective hs ht pr)⟩

def ExactSecond (f : Map4 → ℝ) :=
  ∀ p q, Realizes rows p → Realizes rows q →
    A p - B p = A q - B q → f p = f q → Proper p q

theorem no_extension {f : Map4 → ℝ} (exactly : ExactSecond f)
    (F : Map4 → ℝ) (agree : ∀ p, Realizes rows p → F p = f p)
    (ends : F (arc (-1)) = F (arc 1)) :
    ¬ ContinuousOn F (insert (arc (-1)) (insert (arc 1) (Realizes rows))) := by
  intro cont
  have image : MapsTo arc (Icc (-1) 1) (insert (arc (-1)) (insert (arc 1) (Realizes rows))) := by
    intro t ht
    rcases ht.1.eq_or_lt with eq|h
    · exact .inl (congrArg arc eq.symm)
    rcases ht.2.eq_or_lt with eq|k
    · exact .inr (.inl (congrArg arc eq))
    exact .inr (.inr (arc_spec ⟨h,k⟩).1)
  obtain ⟨p,q,hp,hq,a,b,e,bad⟩ := obstruction (cont.comp arc_continuous.continuousOn image) ends
  rw [agree p hp,agree q hq] at e
  exact bad (exactly p q hp hq (by rw [a,b,sub_self,sub_self]) e)

theorem ratio_exact : ExactSecond (fun p => (code p).2) :=
  fun _ _ hp hq e f => (code_iff hp hq).mp (Prod.ext e f)

/-- Boundedness is compatible with exact recovery on the open domain. -/
noncomputable def clipped (p : Map4) : ℝ :=
  (code p).2 / (1 + |(code p).2|)

theorem clipped_bound (p : Map4) : |clipped p| < 1 := by
  unfold clipped
  have pos : 0 < 1 + |(code p).2| := by positivity
  rw [abs_div,abs_of_pos pos,div_lt_one pos]
  exact lt_add_of_pos_left _ one_pos

theorem clipped_continuous : ContinuousOn clipped (Realizes rows) :=
  code_continuous.snd.div (continuousOn_const.add code_continuous.snd.abs) (fun _ _ => by positivity)

private theorem squeeze {x y : ℝ} (eq : x / (1 + |x|) = y / (1 + |y|)) : x = y := by
  have h := (div_eq_div_iff (by positivity : 1 + |x| ≠ 0) (by positivity : 1 + |y| ≠ 0)).mp eq
  have k := congrArg abs h
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1 + |x|),
    abs_of_pos (by positivity : 0 < 1 + |y|)] at k
  have e : |x| = |y| := by linarith only [k]
  rw [e] at h
  exact mul_right_cancel₀ (by positivity : 1 + |y| ≠ 0) h

theorem clipped_exact : ExactSecond clipped :=
  fun p q hp hq first second => ratio_exact p q hp hq first (squeeze second)

assert_kernel_only clipped_bound
assert_kernel_only clipped_continuous
assert_kernel_only clipped_exact
assert_kernel_only arc_continuous
assert_kernel_only arc_spec
assert_kernel_only arc_injective
assert_kernel_only endpoints_proper
assert_kernel_only endpoints_collide
assert_kernel_only same_ends
assert_kernel_only obstruction
assert_kernel_only no_extension
assert_kernel_only ratio_exact
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
