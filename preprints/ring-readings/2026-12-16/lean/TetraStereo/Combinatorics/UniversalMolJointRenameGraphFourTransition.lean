import TetraStereo.Combinatorics.UniversalMolJointRenameGraphFourMeaning
import TetraStereo.Combinatorics.UniversalMolJointSquareFoldWidth
import TetraStereo.Combinatorics.UniversalMolJointSquareDimension

/-!
# The number of continuous readings changes with isotope position

All five expanded graphs give the same valid placements under the
unit-edge policy. The two distinct marks in opposite positions allow
a reversal fixing both. Moving one mark to the neighboring site
eliminates that reversal. Every nonflat class then splits into two.

Readings classify the strict poses and must extend continuously to
their closure. The lower bounds quantify over arbitrary continuous
functions, including non-polynomial ones.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Marks
open Rename Fold HexagonCage Set

def Exact {X : Type} (t : Pattern) (f : Map4 → X) :=
  ∀ p q, valid t p → valid t q → (f p = f q ↔ same t p q)

def Two (t : Pattern) (f : Map4 → ℝ × ℝ) :=
  (Continuous f ∧ ∀ p ∈ closure (valid t), ∀ q ∈ closure (valid t),
    (f p = f q ↔ same t p q)) ∧
  ∀ g : Map4 → ℝ, ContinuousOn g (valid t) → ¬ Exact t g

def Three (t : Pattern) :=
  (Continuous triple ∧ ∀ p ∈ closure (valid t), ∀ q ∈ closure (valid t),
    (triple p = triple q ↔ same t p q)) ∧
  (∀ f : Map4 → ℝ × ℝ, ContinuousOn f (closure (valid t)) → ¬ Exact t f) ∧
  (ContinuousOn pair (valid t) ∧ Exact t pair)

theorem plain_two : Two .plain polynomial := by
  rw [Two,valid_eq,plain]
  refine ⟨polynomial_exact,?_⟩
  intro g c h
  apply no_scalar c
  rw [Exact,valid_eq,plain] at h
  exact fun p q hp hq => (h p q hp hq).mp

theorem two {t : Pattern} (kind : same t = Related mirror) : Two t diagonals := by
  rw [Two,valid_eq,kind]
  refine ⟨diagonals_exact,?_⟩
  intro g c h
  apply no_scalar_mirror c
  rw [Exact,valid_eq,kind] at h
  exact fun p q hp hq => (h p q hp hq).mp

theorem three {t : Pattern} (kind : same t = Proper) : Three t := by
  simp only [Three,Exact,valid_eq,kind]
  refine ⟨⟨triple_exact.1,?_⟩,no_pair,pair_exact⟩
  intro p hp q hq
  simp only [triple,Prod.mk.injEq]
  refine ⟨fun e => (closure_edges hp).proper (closure_edges hq) e.1 e.2.1 e.2.2,?_⟩
  intro pr
  obtain ⟨m,v⟩ := (sameShape_iff 0 p q).mpr pr
  exact ⟨m 0 2,m 1 3,v 1 2 3⟩

theorem isotope_positions :
    Two .plain polynomial ∧ Two .single diagonals ∧ Two .opposite diagonals ∧
    Three .adjacent ∧ Three .distinct :=
  ⟨plain_two,two single,two opposite,three adjacent,three distinct⟩

variable {p q : Map4}

theorem neg_valid {t : Pattern} (h : valid t p) : valid t (-p) := by
  rw [valid_eq] at h ⊢
  refine ⟨fun _ _ eq => h.1 (neg_injective eq),fun c hc => ?_⟩
  have m : Atlas.IsMetric c := by
    simp [rows] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  exact (Atlas.metric_neg m p).mpr (h.2 c hc)

theorem class_split (hp : valid .opposite p) (hq : valid .opposite q) :
    same .opposite p q ↔ same .adjacent p q ∨ same .adjacent p (-q) := by
  rw [valid_eq] at hp hq
  rw [opposite,adjacent,mirror_iff (edges hp) (edges hq)]
  constructor
  · exact fun h => Atlas.proper_or_neg (metric hp hq h.1 h.2)
  rintro (pr|pr)
  · have d := ((sameShape_iff 0 _ _).mpr pr).1
    exact ⟨d 0 2,d 1 3⟩
  have d := ((sameShape_iff 0 _ _).mpr pr).1
  exact ⟨(d 0 2).trans (Atlas.neg_distance q 0 2),(d 1 3).trans (Atlas.neg_distance q 1 3)⟩

theorem flat_iff (hp : valid .adjacent p) :
    same .adjacent p (-p) ↔ A p + B p = 4 := by
  have hn := neg_valid hp
  rw [valid_eq] at hp hn
  rw [adjacent]
  have law := volume_law hp
  constructor
  · intro pr
    have eq := ((sameShape_iff 0 _ _).mpr pr).2 1 2 3
    rw [Atlas.volume_neg] at eq
    change vol p = -vol p at eq
    have z : vol p = 0 := by linarith only [eq]
    rw [z,zero_pow (by decide),mul_zero] at law
    have u : Feasible (A p) (B p) := necessary hp
    have d := (mul_eq_zero.mp law.symm).resolve_left (mul_pos u.1 u.2.1).ne'
    linarith only [d]
  intro s
  rw [show 4 - A p - B p = 0 by linarith only [s],mul_zero] at law
  have z : vol p = 0 := by nlinarith only [law]
  refine proper hp hn (Atlas.neg_distance _ _ _).symm (Atlas.neg_distance _ _ _).symm ?_
  simp only [vol,Atlas.volume_neg]
  change vol p = -vol p
  rw [z,neg_zero]

/-- At any feasible pair of squared diagonals, opposite labeling has
one class. Adjacent labeling has representatives p and −p, coinciding
exactly on the flat boundary. Both representatives are valid throughout. -/
theorem diagonal_fibers {a b : ℝ} (hab : Feasible a b) :
    ∃ p, Realizes rows p ∧ Realizes rows (-p) ∧
      A p = a ∧ B p = b ∧ A (-p) = a ∧ B (-p) = b ∧
      (∀ q, Realizes rows q → (A q = a ∧ B q = b ↔ same .opposite q p)) ∧
      (∀ q, Realizes rows q → (A q = a ∧ B q = b ↔
        same .adjacent q p ∨ same .adjacent q (-p))) ∧
      (same .adjacent p (-p) ↔ a + b = 4) := by
  let p := sample a b
  obtain ⟨hp,ha,hb⟩ := sample_spec hab
  have valid_of (t : Pattern) {q} (h : Realizes rows q) : valid t q := by
    rwa [valid_eq]
  have hn := neg_valid (valid_of .adjacent hp)
  rw [valid_eq] at hn
  have one (q) (hq : Realizes rows q) : A q = a ∧ B q = b ↔ same .opposite q p := by
    rw [opposite,mirror_iff (edges hq) (edges hp)]
    simp only [ha,hb]
  refine ⟨p,hp,hn,ha,hb,(Atlas.neg_distance p 0 2).trans ha,
    (Atlas.neg_distance p 1 3).trans hb,one,?_,?_⟩
  · intro q hq
    exact (one q hq).trans (class_split (valid_of _ hq) (valid_of _ hp))
  simpa only [ha,hb] using flat_iff (valid_of _ hp)

assert_kernel_only diagonal_fibers
assert_kernel_only plain_two
assert_kernel_only two
assert_kernel_only three
assert_kernel_only isotope_positions
assert_kernel_only neg_valid
assert_kernel_only class_split
assert_kernel_only flat_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Marks
