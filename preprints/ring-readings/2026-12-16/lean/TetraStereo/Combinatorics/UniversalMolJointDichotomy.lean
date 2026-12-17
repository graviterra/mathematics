import TetraStereo.Combinatorics.UniversalMolJointFiber
import TetraStereo.Combinatorics.UniversalMolJointCount
import Mathlib.Algebra.AlgebraicCard

/-!
# Universal exact replay is equivalent to finiteness up to proper motion

If any placement escapes every indexed-root program then the
obstruction is visible on one squared distance. Its actual value
is an interior point of the attainable set for that pair.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Cell HexagonStrip HexagonCage Moment Lens.Transport

variable {n : ℕ} (cs : List (Constraint (Fin n)))

theorem all_replay_iff :
    (∀ p, Realizes cs p → Replays cs p) ↔ FinitePoses cs := by
  constructor
  · intro replay
    by_contra bad
    have inf : (image cs).Infinite := mt (finite_iff cs).mp bad
    have none := (Sheets.imageCount_none_iff _ (query cs) feature (labels n)
      (covers_coordinates (List.finRange n) List.mem_finRange) (labels_full n)).mpr inf
    obtain ⟨j,a,b,lt,wide⟩ := (Sheets.imageCount_none_iff_interval _ (query cs) feature _
      (covers_coordinates (List.finRange n) List.mem_finRange) (labels_full n)).mp none
    obtain ⟨t,trans,mem⟩ := ((Algebraic.countable ℚ ℝ).dense_compl ℝ).exists_mem_open
      isOpen_Ioo (Set.nonempty_Ioo.mpr lt)
    obtain ⟨ρ,h,e⟩ := wide t mem
    apply trans
    change IsAlgebraic ℚ t
    rw [e,feature_eval]
    exact replay_features (replay (decode ρ) ((compile_iff _ _ _ List.mem_finRange).mp h)) j
  intro fin p fit
  have a := mem_algebraicClosure_iff.mpr (probe_algebraic cs fin fit)
  refine (replays_iff _ _).mpr ⟨fit,fun i j => ?_⟩
  exact mem_algebraicClosure_iff.mp
    ((probe_mem cs fin fit (algebraicClosure ℚ ℝ)).mp a (.inl (i,j)))

def rangeOf (ij : Pair n) : Formula Unit :=
  Sheets.marginal (coordinates (List.finRange n)) (query cs) (feature (.inl ij))

theorem rangeOf_iff (ij : Pair n) (t : ℝ) :
    t ∈ ray (rangeOf cs ij) ↔ ∃ p, Realizes cs p ∧ t = sqTable p ij.1 ij.2 := by
  rw [rangeOf,Sheets.marginal_iff _ _ _ (covers_coordinates _ List.mem_finRange)]
  constructor
  · rintro ⟨ρ,h,rfl⟩
    exact ⟨_,(compile_iff _ cs _ List.mem_finRange).mp h,feature_eval ρ _⟩
  rintro ⟨p,h,rfl⟩
  exact ⟨_,encoded cs h,by rw [feature_eval,decode_encode]; rfl⟩

theorem missing_pair {p : Fin n → V} (hp : Realizes cs p) (no : ¬ Replays cs p) :
    ∃ i j, ¬ IsAlgebraic ℚ (sqTable p i j) ∧
      sqTable p i j ∈ interior (ray (rangeOf cs (i,j))) := by
  rw [replays_iff,and_iff_right hp] at no
  push Not at no
  obtain ⟨i,j,h⟩ := no
  refine ⟨i,j,h,?_⟩
  have mem := (rangeOf_iff cs (i,j) _).mpr ⟨p,hp,rfl⟩
  by_contra out
  exact h ⟨_,(cutPolynomial_spec (rangeOf cs (i,j))).1,
    cut_at_frontier _ _ ⟨subset_closure mem,out⟩⟩

assert_kernel_only all_replay_iff
assert_kernel_only rangeOf_iff
assert_kernel_only missing_pair
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
