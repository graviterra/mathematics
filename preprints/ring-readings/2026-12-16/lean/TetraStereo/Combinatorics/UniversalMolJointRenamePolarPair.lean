import TetraStereo.Combinatorics.UniversalMolJointRenamePolar

/-!
# Exactly two evaluations suffice on the unmarked unit four-cycle

At +1 all labellings give the same sum. At −1 a quarter turn negates
the difference, so the minimum records its negative absolute value.
These identities use only the four edge equations and extend through
the limiting collisions. The obstruction to one real evaluation
already holds on strict placements.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep.Polar
open HexagonStrip HexagonCage Source.Four Source.Four.Fold

variable {p q : Map4}

theorem positive_read (hp : UnitEdges p) :
    signal ringGroup 1 p = 8 + 2 * (major p + minor p) := by
  obtain ⟨g,hg,e⟩ := attained ringGroup 1 p
  rw [e,(raw (permuted_edges hp hg)).1]
  have sum := congrArg Prod.fst (sorted p)
  change major p + minor p = Source.Four.A p + B p at sum
  rw [sum]
  rcases ring_diagonals (shifted ringGroup p hg) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,add_comm (B p)]

theorem negative_read (hp : UnitEdges p) :
    signal ringGroup (-1) p = -2 * (major p - minor p) := by
  have u := signal_le ringGroup (-1) p ringGroup.identity
  have v := signal_le ringGroup (-1) p (g := quarter)
    ((mem_cycles _).mpr ⟨false,1,rfl⟩)
  rw [Function.comp_id,(raw hp).2] at u
  rw [(raw hp.rotate).2,(quarter_readings p).1,(quarter_readings p).2] at v
  obtain ⟨g,hg,e⟩ := attained ringGroup (-1) p
  rw [(raw (permuted_edges hp hg)).2] at e
  unfold major minor
  rcases ring_diagonals (shifted ringGroup p hg) with ⟨a,b⟩|⟨a,b⟩ <;>
    rw [a,b] at e
  all_goals
    rcases le_total (Source.Four.A p) (B p) with h|h
    · rw [max_eq_right h,min_eq_left h]
      linarith only [u,v,e,h]
    rw [max_eq_left h,min_eq_right h]
    linarith only [u,v,e,h]

theorem decode (hp : UnitEdges p) :
    major p = (signal ringGroup 1 p - 8 - signal ringGroup (-1) p) / 4 ∧
    minor p = (signal ringGroup 1 p - 8 + signal ringGroup (-1) p) / 4 := by
  rw [positive_read hp,negative_read hp]
  constructor <;> ring

theorem pair_exact (hp : UnitEdges p) (hq : UnitEdges q) :
    (signal ringGroup 1 p = signal ringGroup 1 q ∧
     signal ringGroup (-1) p = signal ringGroup (-1) q) ↔ Related ringGroup p q := by
  refine ⟨?_,fun h => ⟨invariant _ _ _ _ h,invariant _ _ _ _ h⟩⟩
  rintro ⟨a,b⟩
  rw [sorted_iff hp hq,(decode hp).1,(decode hp).2,a,b]
  exact ⟨(decode hq).1.symm,(decode hq).2.symm⟩

theorem one_fails (t : ℝ) :
    ¬ ∀ p q, Realizes rows p → Realizes rows q →
      signal ringGroup t p = signal ringGroup t q → Related ringGroup p q :=
  no_scalar (continuous_signal ringGroup t).continuousOn

assert_kernel_only positive_read
assert_kernel_only negative_read
assert_kernel_only decode
assert_kernel_only pair_exact
assert_kernel_only one_fails

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename.Sweep.Polar
