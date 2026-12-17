import TetraStereo.Combinatorics.UniversalMolJointSquareFoldNoise
import TetraStereo.Combinatorics.UniversalMolJointSquareFoldReplay

/-!
# Every positive error restores the full ambiguity bounds

Require exact replay and algebraic Cartesian coordinates on both poses.
At any positive error allowance the optimal worst-case diameter is still
the same as on all real placements. Both losses use squared diagonals.
One keeps their labels and the other sorts them first.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Set

noncomputable def ordered (p : Map4) := (major p,minor p)

theorem ordered_continuous : Continuous ordered := by
  unfold ordered major minor A B
  fun_prop

def ReplayBound (g : Map4 → ℝ × ℝ) (f : Map4 → ℝ) (δ r : ℝ) :=
  ∀ p q, Archive.Exact rows p → Archive.Exact rows q → |f p - f q| ≤ 2*δ →
    dist (g p) (g q) ≤ r

variable {f : Map4 → ℝ} {g : Map4 → ℝ × ℝ} {r L δ ε : ℝ}

theorem ReplayBound.transfer (h : ReplayBound g f δ r)
    (cf : ContinuousOn f (Realizes rows)) (cg : Continuous g) (lt : ε < δ)
    (p q : Map4) (hp : Realizes rows p) (hq : Realizes rows q) (e : |f p - f q| ≤ 2*ε) :
    dist (g p) (g q) ≤ r := by
  by_contra! far
  have near : dist (f p) (f q) < 2*δ := by
    rw [Real.dist_eq]
    linarith
  obtain ⟨a,b,u,v,c,d⟩ := (Archive.close_far cf cg.continuousOn (2*δ) r).mp ⟨p,q,hp,hq,near,far⟩
  rw [Real.dist_eq] at c
  exact d.not_ge (h a b u v c.le)

theorem ReplayBound.unlabelled (h : ReplayBound ordered f δ r)
    (c : ContinuousOn f (Realizes rows)) (lt : ε < δ) : Ambiguity f ε r := by
  intro p q hp hq e
  simpa only [ordered,Prod.dist_eq,Real.dist_eq,max_le_iff] using
    h.transfer c ordered_continuous lt p q hp hq e

theorem ReplayBound.labelled (h : ReplayBound diagonals f δ r)
    (c : ContinuousOn f (Realizes rows)) (lt : ε < δ) : Noisy f ε r := by
  intro p q hp hq e
  simpa only [diagonals,Prod.dist_eq,Real.dist_eq,max_le_iff] using
    h.transfer c diagonals_exact.1 lt p q hp hq e

theorem replay_lower (h : ReplayBound ordered f δ r)
    (c : ContinuousOn f (Realizes rows)) (pos : 0 < δ) : 2 ≤ r :=
  lower_bound c (h.unlabelled c pos) le_rfl

theorem replay_near_two (c : ContinuousOn f (Realizes rows)) (pos : 0 < δ) (lt : r < 2) :
    ∃ p q, Archive.Exact rows p ∧ Archive.Exact rows q ∧ |f p - f q| < 2*δ ∧
      (r < |major p - major q| ∨ r < |minor p - minor q|) := by
  have no : ¬ ReplayBound ordered f (δ/2) r :=
    fun h => lt.not_ge (replay_lower h c (half_pos pos))
  unfold ReplayBound at no
  push Not at no
  obtain ⟨p,q,a,b,x,y⟩ := no
  exact ⟨p,q,a,b,by linarith,by simpa only [ordered,Prod.dist_eq,Real.dist_eq,lt_max_iff] using y⟩

theorem replay_sharp (pos : 0 < δ) :
    (∃ f, ContinuousOn f (Realizes rows) ∧ ReplayBound ordered f δ r) ↔ 2 ≤ r := by
  refine ⟨fun ⟨_,c,h⟩ => replay_lower h c pos,fun le => ?_⟩
  obtain ⟨u,c,_,h⟩ := (plateau pos pos.le le_rfl).mpr le
  refine ⟨u,c,?_⟩
  intro p q hp hq e
  simpa only [ordered,Prod.dist_eq,Real.dist_eq,max_le_iff] using h p q hp.fit hq.fit e

open Filter
open scoped Topology

private theorem pass {F : ℝ → ℝ} (cont : Continuous F) (pos : 0 < δ)
    (h : ∀ u, 0 < u → u < δ → F u ≤ r) : F δ ≤ r := by
  apply le_of_tendsto (cont.continuousWithinAt (x := δ) (s := Iio δ)).tendsto
  filter_upwards [Ioo_mem_nhdsLT pos] with u hu
  exact h u hu.1 hu.2

theorem replay_labelled (scale : 0 < L) (pos : 0 < δ) :
    (∃ f, ContinuousOn f (Realizes rows) ∧ Gain f L ∧ ReplayBound diagonals f δ r) ↔
      min 4 (2+2*δ/L) ≤ r := by
  constructor
  · rintro ⟨f,c,g,h⟩
    exact pass (F := fun t => min 4 (2+2*t/L)) (by fun_prop) pos fun _ u v =>
      (labelled scale u.le).mp ⟨f,c,g,h.labelled c v⟩
  intro le
  obtain ⟨f,c,g,h⟩ := (labelled scale pos.le).mpr le
  refine ⟨f,c,g,?_⟩
  intro p q hp hq e
  simpa only [diagonals,Prod.dist_eq,Real.dist_eq,max_le_iff] using h p q hp.fit hq.fit e

theorem replay_unlabelled (scale : 0 < L) (pos : 0 < δ) :
    (∃ f, ContinuousOn f (Realizes rows) ∧ Gain f L ∧ ReplayBound ordered f δ r) ↔
      min 4 (max 2 (2*δ/L)) ≤ r := by
  constructor
  · rintro ⟨f,c,g,h⟩
    exact pass (F := fun t => min 4 (max 2 (2*t/L))) (by fun_prop) pos fun _ u v =>
      (unlabelled scale u.le).mp ⟨f,c,g,h.unlabelled c v⟩
  intro le
  obtain ⟨f,c,g,h⟩ := (unlabelled scale pos.le).mpr le
  refine ⟨f,c,g,?_⟩
  intro p q hp hq e
  simpa only [ordered,Prod.dist_eq,Real.dist_eq,max_le_iff] using h p q hp.fit hq.fit e

/-- Any continuous extension of an exact classifier of replayable shapes
has zero sorted-diagonal ambiguity at equality. Every positive report
tolerance forces diameter at least two, even if both inputs have
algebraic coordinates in the supplied coordinate frame. -/
theorem replay_jump (c : ContinuousOn f (Realizes rows))
    (sep : ∀ p q, Moment.Replays rows p → Moment.Replays rows q → f p = f q →
      Rename.Related ringGroup p q) :
    ReplayBound ordered f 0 0 ∧
      ∀ δ r : ℝ, 0 < δ → ReplayBound ordered f δ r → 2 ≤ r := by
  refine ⟨?_,fun _ _ pos h => replay_lower h c pos⟩
  intro p q hp hq close
  have eq := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using close : |f p - f q| ≤ 0))
  obtain ⟨a,b⟩ := sorted_of_related (sep _ _ hp.1 hq.1 eq)
  simp [ordered,a,b]

assert_kernel_only replay_jump
assert_kernel_only ReplayBound.transfer
assert_kernel_only replay_lower
assert_kernel_only replay_near_two
assert_kernel_only replay_sharp
assert_kernel_only replay_labelled
assert_kernel_only replay_unlabelled

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
