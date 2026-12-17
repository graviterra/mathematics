import TetraStereo.Combinatorics.UniversalMolJointSourceFour

/-!
# A sharp obstruction to a single continuous reading on a four-cycle

The loss is the diameter of one report fiber measured by the larger
absolute change of the two squared diagonals. A continuous scalar has
worst-case diameter at least two, even if it may depend on coordinates.
The difference of the two squared diagonals attains this bound.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
open HexagonStrip HexagonCage Set

abbrev Map4 := Fin 4 → V
noncomputable def A (p : Map4) := ‖p 0-p 2‖^2
noncomputable def B (p : Map4) := ‖p 1-p 3‖^2
noncomputable def sample (a b : ℝ) : Map4 :=
  frame (Real.sqrt (a/4)) (Real.sqrt (b/4)) (Real.sqrt (1-a/4-b/4))

theorem sample_spec {a b : ℝ} (h : Feasible a b) :
    Realizes rows (sample a b) ∧ A (sample a b) = a ∧ B (sample a b) = b := by
  obtain ⟨ha,hb,le⟩ := h
  have hx : (Real.sqrt (a/4))^2 = a/4 := Real.sq_sqrt (by positivity)
  have hy : (Real.sqrt (b/4))^2 = b/4 := Real.sq_sqrt (by positivity)
  have hz : (Real.sqrt (1-a/4-b/4))^2 = 1-a/4-b/4 := Real.sq_sqrt (by linarith only [le])
  obtain ⟨fit,u,v⟩ := frame_fit (x := Real.sqrt (a/4)) (y := Real.sqrt (b/4))
    (z := Real.sqrt (1-a/4-b/4)) (by positivity) (by positivity) (by linarith only [hx,hy,hz])
  unfold A B sample
  exact ⟨fit,by linarith only [u,hx],by linarith only [v,hy]⟩

theorem continuous_sample (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => sample (x t) (y t)) := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro k
  change Continuous (fun t => sample (x t) (y t) i k)
  have a : Continuous (fun t => Real.sqrt (x t / 4)) := by fun_prop
  have b : Continuous (fun t => Real.sqrt (y t / 4)) := by fun_prop
  have c : Continuous (fun t => Real.sqrt (1 - x t / 4 - y t / 4)) := by fun_prop
  fin_cases i <;> fin_cases k <;>
    first | exact a | exact b | exact c | exact a.neg | exact b.neg
          | exact (show Continuous (fun _ : ℝ => (0 : ℝ)) from continuous_const)

def Bounds (f : Map4 → ℝ) (r : ℝ) :=
  ∀ p q, Realizes rows p → Realizes rows q → f p = f q →
    |A p - A q| ≤ r ∧ |B p - B q| ≤ r

variable {f : Map4 → ℝ} {r : ℝ}

theorem bridge (cont : ContinuousOn f (Realizes rows)) (bound : Bounds f r)
    {a b c d u v : ℝ} (h : Feasible a b) (k : Feasible c d) (l : Feasible u v)
    (mid : f (sample u v) ∈ uIcc (f (sample a b)) (f (sample c d))) :
    ∃ t ∈ Icc (0:ℝ) 1, |(1-t)*a+t*c-u| ≤ r ∧ |(1-t)*b+t*d-v| ≤ r := by
  let x := fun t : ℝ => (1-t)*a+t*c
  let y := fun t : ℝ => (1-t)*b+t*d
  have good (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Feasible (x t) (y t) := by
    obtain ⟨t0,t1⟩ := ht
    obtain ⟨ha,hb,ab⟩ := h
    obtain ⟨hc,hd,cd⟩ := k
    have mix (i j : ℝ) (hi : 0 < i) (hj : 0 < j) : 0 < (1-t)*i+t*j := by
      rcases t1.eq_or_lt with e|lt
      · simpa [e] using hj
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) hi) (mul_nonneg t0 hj.le)
    refine ⟨mix _ _ ha hc,mix _ _ hb hd,?_⟩
    unfold x y
    linarith only [mul_le_mul_of_nonneg_left ab (sub_nonneg.mpr t1),
      mul_le_mul_of_nonneg_left cd t0]
  have g : ContinuousOn (fun t => f (sample (x t) (y t))) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact cont.comp (continuous_sample x y (by unfold x; fun_prop)
      (by unfold y; fun_prop)).continuousOn (fun t ht => (sample_spec (good t ht)).1)
  have bet : f (sample u v) ∈ uIcc (f (sample (x 0) (y 0))) (f (sample (x 1) (y 1))) := by
    simpa [x,y] using mid
  obtain ⟨t,ht,e⟩ := intermediate_value_uIcc g bet
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨p,pa,pb⟩ := sample_spec (good t ht)
  obtain ⟨q,qa,qb⟩ := sample_spec l
  refine ⟨t,ht,?_⟩
  simpa only [pa,pb,qa,qb] using bound _ _ p q e

theorem middle (x y z : ℝ) : x ∈ uIcc y z ∨ y ∈ uIcc x z ∨ z ∈ uIcc x y := by
  rcases le_total x y with h|h
  · rcases le_total z x with k|k
    · exact .inl (mem_uIcc_of_ge k h)
    rcases le_total z y with l|l
    · exact .inr (.inr (mem_uIcc_of_le k l))
    exact .inr (.inl (mem_uIcc_of_le h l))
  rcases le_total z y with k|k
  · exact .inr (.inl (mem_uIcc_of_ge k h))
  rcases le_total z x with l|l
  · exact .inr (.inr (mem_uIcc_of_ge k l))
  exact .inl (mem_uIcc_of_le h l)

theorem lower (cont : ContinuousOn f (Realizes rows)) (bound : Bounds f r) : 2 ≤ r := by
  have hr : 0 ≤ r := by
    have h := (sample_spec (a := 1) (b := 1) (by unfold Feasible; norm_num)).1
    exact le_trans (abs_nonneg _) (bound _ _ h h rfl).1
  by_contra! lt
  let x := (2-r)/3
  let y := x+2+r
  have h : Feasible x x := by unfold Feasible x; constructor <;> [linarith;constructor <;> linarith]
  have k : Feasible y x := by unfold Feasible y x; constructor <;> [linarith;constructor <;> linarith]
  have l : Feasible x y := ⟨k.2.1,k.1,by rw [add_comm]; exact k.2.2⟩
  rcases middle (f (sample x x)) (f (sample y x)) (f (sample x y)) with m|m|m
  · obtain ⟨t,_,p,q⟩ := bridge cont bound k l h m
    unfold y at p q
    linarith only [lt,(abs_le.mp p).2,(abs_le.mp q).2]
  · obtain ⟨t,_,p,_⟩ := bridge cont bound h l k m
    unfold y at p
    linarith only [(abs_le.mp p).1]
  obtain ⟨t,_,_,q⟩ := bridge cont bound h k l m
  unfold y at q
  linarith only [(abs_le.mp q).1]

theorem sharp (r : ℝ) :
    (∃ f, ContinuousOn f (Realizes rows) ∧ Bounds f r) ↔ 2 ≤ r := by
  refine ⟨fun ⟨_,c,b⟩ => lower c b,fun le => ⟨fun p => A p - B p,?_,?_⟩⟩
  · unfold A B
    fun_prop
  intro p q hp hq eq
  obtain ⟨a,b,c⟩ := necessary hp
  obtain ⟨u,v,w⟩ := necessary hq
  unfold A B at eq ⊢
  constructor <;> rw [abs_le] <;> constructor <;> linarith

assert_kernel_only sample_spec
assert_kernel_only continuous_sample
assert_kernel_only middle
assert_kernel_only bridge
assert_kernel_only lower
assert_kernel_only sharp
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
