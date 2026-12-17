import TetraStereo.Combinatorics.UniversalMolJointChordSeek
import TetraStereo.Combinatorics.UniversalMolJointDenseSparse
import TetraStereo.Combinatorics.UniversalMolJointForceGrid
import TetraStereo.Combinatorics.UniversalMolJointFork

/-!
# Recursive counting with a finite geometric budget

A missing answer means only that this shortcut declined the problem.
For a split to report a number, both recursive calls must report one.
Each new pinned distance is available to all subsequent triangle tests.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
open HexagonStrip HexagonCage HexagonCage.Runtime Atlas Atlas.Height

variable {n : ℕ}

abbrev Rows (n : ℕ) := List (Constraint (Fin n))
abbrev Counter (n : ℕ) := Rows n → Meter (Option ℕ)

def Correct (f : Counter n) :=
  ∀ cs k, (f cs).out = some k → count cs = some k

def ready (cs : Rows n) (k : Pick n) :=
  ∀ ij a, k = some (ij,a) → ∀ p, Realizes cs p → Action.Says (table p ij.1 ij.2) a

def enter (f : Counter n) (cs : Rows n) (ij : Fin n × Fin n) (q : ℚ) :=
  (unitOp (pin cs ij.1 ij.2 q)).next f

def follow (f : Counter n) (cs : Rows n) : Pick n → Meter (Option ℕ)
  | none | some (_, .skip) => unitOp none
  | some (_, .reject) => unitOp (some 0)
  | some (ij, .fix q) => enter f cs ij q
  | some (ij, .fork q r) => (enter f cs ij q).both (enter f cs ij r) sumCounts

theorem follow_ok {f : Counter n} (hf : Correct f) (cs : Rows n) (k : Pick n)
    (hk : ready cs k) (m : ℕ) (e : (follow f cs k).out = some m) : count cs = some m := by
  rcases k with _|⟨ij,a⟩
  · contradiction
  have h := hk ij a rfl
  cases a with
  | skip => contradiction
  | reject =>
    rw [(count_zero_iff _).mpr (by rintro ⟨p,hp⟩; exact h p hp)]
    exact e
  | fix q =>
    rw [count_pin cs ij.1 ij.2 q (fun p hp => h p hp)]
    exact hf _ _ e
  | fork q r =>
    have hne : q ≠ r ∨ ¬ ∃ p, Realizes cs p := by
      by_cases b : ∃ p, Realizes cs p
      · obtain ⟨p,hp⟩ := b
        exact Or.inl (h p hp).1
      exact Or.inr b
    change sumCounts (f (pin cs ij.1 ij.2 q)).out (f (pin cs ij.1 ij.2 r)).out = some m at e
    cases l : (f (pin cs ij.1 ij.2 q)).out <;> rw [l] at e
    · contradiction
    cases u : (f (pin cs ij.1 ij.2 r)).out <;> rw [u] at e
    · contradiction
    have L := hf _ _ l
    have R := hf _ _ u
    rcases hne with ne|no
    · rw [count_fork_all cs ij.1 ij.2 q r ne (fun p hp => (h p hp).2),L,R]
      exact e
    have void (x : ℚ) : count (pin cs ij.1 ij.2 x) = some 0 :=
      (count_zero_iff _).mpr fun ⟨p,hp⟩ => no ⟨p,((pin_iff _ _ _ _ p).mp hp).1⟩
    rw [(count_zero_iff cs).mpr no]
    rw [← L,← R,void,void] at e
    exact e

variable (o : Fin n) (vs : List (View (Fin n))) (ps : List (Fin n × Fin n))

def walk : ℕ → Counter n
  | 0 => fun cs => (observedM cs).next fun O => sparseCountM o O cs
  | k+1 => fun cs => (observedM cs).next fun O =>
    (sparseCountM o O cs).next fun r =>
      if r.isSome then unitOp r
      else (seek O vs ps).next (follow (walk k) cs)

theorem seek_ready (cs : Rows n) :
    ready cs (seek (observedM cs).out vs ps).out := by
  intro ij a ok p hp
  rw [← (seek_hit _ _ _ ok).2.1]
  exact probe_sound _ _ (observedM_sound cs p hp) ij

theorem walk_ok (k : ℕ) : Correct (walk o vs ps k) := by
  induction k with
  | zero =>
    intro cs m eq
    exact sparseCountM_spec o _ cs (observedM_sound cs) m eq
  | succ k ih =>
    intro cs m eq
    simp only [walk,Meter.next] at eq
    by_cases b : (sparseCountM o (observedM cs).out cs).out.isSome = true
    · rw [if_pos b] at eq
      exact sparseCountM_spec o _ cs (observedM_sound cs) m eq
    rw [if_neg b] at eq
    exact follow_ok ih cs _ (seek_ready vs ps cs) m eq

assert_kernel_only follow_ok
assert_kernel_only seek_ready
assert_kernel_only walk_ok
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
