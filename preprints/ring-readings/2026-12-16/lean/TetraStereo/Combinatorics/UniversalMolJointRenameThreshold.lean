import TetraStereo.Combinatorics.UniversalMolJointRenameDefinable
import TetraStereo.Combinatorics.UniversalMolJointRenameCollisionFour

/-!
# A four-cycle detects the exact arithmetic threshold of a universal encoder

For a fixed real base, a single rule is used at every size, for every
scheme and without looking at the constraints. Exact separation on
the replays of the unit four-cycle alone forces transcendence. This
condition suffices everywhere on algebraic shapes. No base separates
the entire real four-cycle.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage
open Moment Source.Four Source.Four.Fold
namespace Sweep

def UniversalBase (t : ℝ) : Prop :=
  ∀ (n : ℕ) (G : Scheme n) (p q : Fin n → V),
    AlgebraicVector (values p) → AlgebraicVector (values q) →
    (signal G t p = signal G t q ↔ Related G p q)

def FourTest (t : ℝ) : Prop :=
  ∀ p q, Replays rows p → Replays rows q →
    signal ringGroup t p = signal ringGroup t q → Related ringGroup p q

theorem four_test_iff (t : ℝ) : FourTest t ↔ Transcendental ℚ t := by
  constructor
  · intro sep alg
    obtain ⟨p,q,hp,hq,_,_,eq,ne⟩ := Collision.four (continuous_signal ringGroup t).continuousOn
      (definable ringGroup rows alg)
    exact ne (sep p q hp hq eq)
  exact fun ht p q hp hq => (exact_replays ringGroup t p q ht hp hq).mp

theorem four_universal (t : ℝ) : FourTest t ↔ UniversalBase t := by
  refine ⟨fun sep _ G p q => exact_algebraic G t p q ((four_test_iff t).mp sep),?_⟩
  intro sep p q hp hq
  exact (sep 4 ringGroup p q (replay_features hp) (replay_features hq)).mp

theorem universal_iff (t : ℝ) : UniversalBase t ↔ Transcendental ℚ t :=
  (four_universal t).symm.trans (four_test_iff t)

theorem definable_iff (t : ℝ) :
    Collision.Definable rows (signal ringGroup t) ↔ IsAlgebraic ℚ t := by
  refine ⟨?_,definable ringGroup rows⟩
  intro defn
  by_contra ht
  obtain ⟨p,q,hp,hq,_,_,eq,ne⟩ :=
    Collision.four (continuous_signal ringGroup t).continuousOn defn
  exact ne ((four_test_iff t).mpr ht p q hp hq eq)

theorem universal_in_every_interval {a b : ℝ} (h : a < b) :
    ∃ t ∈ Set.Ioo a b, UniversalBase t := by
  obtain ⟨t,ht,mem⟩ := ((Algebraic.countable ℚ ℝ).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.mpr h)
  exact ⟨t,mem,(universal_iff t).mpr ht⟩

theorem real_collision (t : ℝ) :
    ∃ p q, Realizes rows p ∧ Realizes rows q ∧
      signal ringGroup t p = signal ringGroup t q ∧ ¬ Related ringGroup p q := by
  have no := no_scalar (continuous_signal ringGroup t).continuousOn
  push Not at no
  exact no

assert_kernel_only four_test_iff
assert_kernel_only four_universal
assert_kernel_only universal_iff
assert_kernel_only definable_iff
assert_kernel_only universal_in_every_interval
assert_kernel_only real_collision
end Sweep
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
