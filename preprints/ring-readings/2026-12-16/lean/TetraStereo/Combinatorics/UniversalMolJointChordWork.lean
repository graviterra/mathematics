import TetraStereo.Combinatorics.UniversalMolJointChordWalk

/-!
# Arithmetic work of the rational search tree

Both children are charged. The data-dependent bound charges every
candidate pair even when a usable split is found early. The tested
triangles and targets are generated once and shared by the tree.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
open HexagonStrip HexagonCage HexagonCage.Runtime Atlas Atlas.Height

variable {n : ℕ} (o : Fin n) (vs : List (View (Fin n))) (ps : List (Fin n × Fin n))

def followCost (b : Rows n → ℕ) (cs : Rows n) : Pick n → ℕ
  | some (ij, .fix q) => b (pin cs ij.1 ij.2 q) + 2
  | some (ij, .fork q r) => b (pin cs ij.1 ij.2 q) + b (pin cs ij.1 ij.2 r) + 5
  | _ => 1

theorem follow_steps {f : Counter n} {b : Rows n → ℕ} (h : ∀ cs, (f cs).steps ≤ b cs)
    (cs : Rows n) (k : Pick n) : (follow f cs k).steps ≤ followCost b cs k := by
  rcases k with _|⟨ij,a⟩
  · exact le_rfl
  have bound (r : ℚ) := h (pin cs ij.1 ij.2 r)
  cases a with
  | fix q =>
    have := bound q
    simp only [follow,enter,unitOp,Meter.next,followCost]; omega
  | fork q r =>
    have l := bound q
    have u := bound r
    simp only [follow,enter,unitOp,Meter.next,Meter.both,followCost]; omega
  | _ => exact le_rfl

def localCost (n m : ℕ) := observedCost n m + sparseCountCost n m + 1

def walkCost : ℕ → Rows n → ℕ
  | 0,cs => localCost n cs.length
  | k+1,cs =>
    let O := (observedM cs).out
    localCost n cs.length + 1 +
      if (sparseCountM o O cs).out.isSome then 1
      else cells ps (probeCost O vs) + followCost (walkCost k) cs (seek O vs ps).out + 1

theorem walk_steps (k : ℕ) (cs : Rows n) :
    (walk o vs ps k cs).steps ≤ walkCost o vs ps k cs := by
  induction k generalizing cs with
  | zero =>
    have a := observedM_steps cs
    have b := sparseCountM_steps o (observedM cs).out cs
    simp only [walk,Meter.next,walkCost,localCost]
    omega
  | succ k ih =>
    have a := observedM_steps cs
    have b := sparseCountM_steps o (observedM cs).out cs
    have c := seek_steps (observedM cs).out vs ps
    have d := follow_steps ih cs (seek (observedM cs).out vs ps).out
    simp only [walk,Meter.next,walkCost,localCost]
    split <;> simp only [unitOp] <;> omega

def quickM (cs : Rows n) : Meter (Option ℕ) :=
  (viewsM n).next fun views => (targetsM n).next fun pairs =>
    (unitOp (n^2)).next fun fuel => walk o views pairs fuel cs

def quickCost (cs : Rows n) :=
  viewsCost n + targetsCost n + walkCost o (viewsM n).out (targetsM n).out (n^2) cs + 4

theorem quick_steps (cs : Rows n) : (quickM o cs).steps ≤ quickCost o cs := by
  have a := viewsM_steps n
  have b := targetsM_steps n
  have d := walk_steps o (viewsM n).out (targetsM n).out (n^2) cs
  simp only [quickM,quickCost,Meter.next,unitOp]
  omega

theorem quick_correct : Correct (quickM o) :=
  walk_ok o (viewsM n).out (targetsM n).out (n^2)

theorem quick_exact (cs : Rows n) (k : ℕ) (ok : (quickM o cs).out = some k) :
    ∃ p : Fin k → Fin n → V, (∀ i, Realizes cs (p i)) ∧
      (∀ i j, Proper (p i) (p j) → i = j) ∧
      ∀ q, Realizes cs q → ∃ i, Proper q (p i) :=
  (count_exact cs k).mp (quick_correct o cs k ok)

assert_kernel_only follow_steps
assert_kernel_only walk_steps
assert_kernel_only quick_steps
assert_kernel_only quick_correct
assert_kernel_only quick_exact
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
