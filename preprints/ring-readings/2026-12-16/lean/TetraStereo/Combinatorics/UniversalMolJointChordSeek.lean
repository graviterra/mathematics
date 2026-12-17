import TetraStereo.Combinatorics.UniversalMolJointChordAction
import TetraStereo.Combinatorics.UniversalMolJointChordIndices

/-!
# Find the first unresolved pair with an actionable triangle intersection

Search skips known entries, including distance pins from earlier
branches. The list of views and list of pairs are shared by all calls.
A negative answer means the local rules have no move left.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
open HexagonStrip HexagonCage HexagonCage.Runtime Atlas Atlas.Height

variable {n : ℕ} (O : Observations (Fin n)) (vs : List (View (Fin n)))

def probe (ij : Fin n × Fin n) : Meter Action :=
  (unitOp (O ij.1 ij.2)).next fun q =>
    if q.isSome then unitOp .skip else (scan O ij.1 ij.2 vs).next act

def probeCost (ij : Fin n × Fin n) : ℕ :=
  if (O ij.1 ij.2).isSome then 3
  else 2*vs.length + actCost (scan O ij.1 ij.2 vs).out + 4

theorem probe_steps (ij : Fin n × Fin n) : (probe O vs ij).steps ≤ probeCost O vs ij := by
  have h := act_steps (scan O ij.1 ij.2 vs).out
  simp only [probe,probeCost,Meter.next,unitOp,scan_steps]
  split <;> dsimp only <;> omega

theorem probe_sound {p : Fin n → V}
    (h : ∀ x y q, O x y = some q → table p x y = (q : ℝ)) (ij : Fin n × Fin n) :
    Action.Says (table p ij.1 ij.2) (probe O vs ij).out := by
  simp only [probe,unitOp,Meter.next]
  by_cases m : (O ij.1 ij.2).isSome = true
  · rw [if_pos m]; trivial
  rw [if_neg m]
  exact act_sound ((scan_iff _ _ _ _ _).mpr (fun v _ => read_sound O _ _ h v))

abbrev Pick (n : ℕ) := Option ((Fin n × Fin n) × Action)

def seek : List (Fin n × Fin n) → Meter (Pick n)
  | [] => unitOp none
  | ij :: ps => (probe O vs ij).next fun a =>
    if a = .skip then seek ps else unitOp (some (ij,a))

theorem seek_steps (ps : List (Fin n × Fin n)) :
    (seek O vs ps).steps ≤ cells ps (probeCost O vs) := by
  induction ps with
  | nil => exact le_rfl
  | cons ij ps ih =>
    have h := probe_steps O vs ij
    simp only [seek,Meter.next,unitOp,cells,List.map_cons,List.sum_cons] at ih ⊢
    split <;> (try dsimp only) <;> omega

theorem seek_hit (ps : List (Fin n × Fin n)) {ij : Fin n × Fin n} {a : Action}
    (ok : (seek O vs ps).out = some (ij,a)) :
    ij ∈ ps ∧ (probe O vs ij).out = a ∧ a ≠ .skip ∧ O ij.1 ij.2 = none := by
  induction ps with
  | nil => contradiction
  | cons x ps ih =>
    rw [seek,Meter.next] at ok
    by_cases e : (probe O vs x).out = .skip
    · rw [if_pos e] at ok
      obtain ⟨m,b⟩ := ih ok
      exact ⟨List.mem_cons_of_mem _ m,b⟩
    rw [if_neg e] at ok
    cases Option.some.inj ok
    refine ⟨List.mem_cons_self,rfl,e,?_⟩
    cases known : O ij.1 ij.2 with
    | none => rfl
    | some q => exact False.elim (e (by simp [probe,Meter.next,unitOp,known]))

theorem seek_none (ps : List (Fin n × Fin n)) :
    (seek O vs ps).out = none ↔ ∀ ij ∈ ps, (probe O vs ij).out = .skip := by
  induction ps with
  | nil => simp [seek,unitOp]
  | cons ij ps ih =>
    by_cases h : (probe O vs ij).out = .skip <;>
      simp [seek,Meter.next,unitOp,h,ih]

theorem all_views (i j : Fin n) (d : ℝ) :
    Fiber.Allows d (scan O i j (viewsM n).out).out ↔
      ∀ v e, read O i j v = some e → e.Holds d := by
  simp only [scan_iff,viewsM_full,forall_const]

assert_kernel_only probe_steps
assert_kernel_only probe_sound
assert_kernel_only seek_steps
assert_kernel_only seek_hit
assert_kernel_only seek_none
assert_kernel_only all_views
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
