import TetraStereo.Combinatorics.UniversalMolJointForceAngle

/-!
# Extracting a forced squared distance without eliminating coordinates

Try a direct measurement first. Otherwise scan angle rows, looking up
both adjacent sides anywhere in the input. Every reported value holds
in every common realization. Failure to extract a number here leaves
the question open. Conflicting rows require a separate feasibility test.

Fixed-arity row tests, endpoint comparisons and rational arithmetic use
the arithmetic RAM model. Each side lookup pays for its full list scan.
The worst-case bound per queried pair is quadratic in the row count.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open HexagonStrip HexagonCage.Runtime DistanceRows

variable {n : ℕ} (cs : List (Constraint (Fin n))) (i j : Fin n)

def forceM : Meter (Option ℚ) :=
  (sideM cs true i j).next fun known =>
    match known with
    | some q => unitOp (some q)
    | none => gather (angleM cs i j) cs

def forceCost :=
  sideCost cs.length i j + (match (sideM cs true i j).out with
    | some _ => 1
    | none => cells cs (angleCost cs.length i j)) + 1

theorem forceM_steps : (forceM cs i j).steps = forceCost cs i j := by
  cases h : (sideM cs true i j).out <;>
    simp only [forceM,Meter.next,sideM_steps,h,unitOp,gather_steps,angleM_steps,forceCost]

theorem forceCost_bound : forceCost cs i j ≤ 4*cs.length^2 + 8*cs.length + 3 := by
  have side : sideCost cs.length i j ≤ 2*cs.length + 1 := by
    unfold sideCost loop
    split <;> omega
  have angles := cells_le (xs := cs) (f := angleCost cs.length i j)
    (Nat.le_refl cs.length) (fun c _ => angleCost_bound cs.length i j c)
  suffices forceCost cs i j ≤
      (2*cs.length+1) + loop cs.length (4*cs.length+5) + 1 by
    apply this.trans
    unfold loop
    exact le_of_eq (by ring)
  unfold forceCost
  apply Nat.add_le_add_right
  apply Nat.add_le_add side
  split
  · exact Nat.le_add_right _ _
  exact angles

theorem forceM_sound (p : Fin n → V) (hp : Realizes cs p) (r : ℚ)
    (h : (forceM cs i j).out = some r) : ‖p i - p j‖^2 = (r : ℝ) := by
  simp only [forceM,Meter.next] at h
  cases e : (sideM cs true i j).out with
  | some q =>
    simp only [e,unitOp,Option.some.injEq] at h
    subst r
    exact sideM_sound cs true i j p hp e
  | none =>
    rw [e] at h
    obtain ⟨c,hc,hit⟩ := gather_mem (angleM cs i j) cs h
    exact angleM_sound cs i j p hp c (hp.2 c hc) hit

theorem forceM_perm {ds : List (Constraint (Fin n))} (h : cs.Perm ds) :
    (forceM cs i j).out = (forceM ds i j).out := by
  simp only [forceM,Meter.next,sideM_perm h]
  cases (sideM ds true i j).out with
  | some => rfl
  | none =>
    exact (gather_perm _ h).trans (gather_congr ds (angleM_perm h i j))

theorem forceM_rev : (forceM cs i j).out = (forceM cs j i).out := by
  simp only [forceM,Meter.next,sideM_rev cs true i j]
  cases (sideM cs true j i).out with
  | some => rfl
  | none => exact gather_congr cs (angleM_rev cs i j)

@[simp] theorem forceM_self : (forceM cs i i).out = some 0 := by
  simp [forceM,Meter.next,sideM,unitOp]

#guard (forceM (n := 3)
  [.bend 2 1 0 (.exactly (-1/2)),.nonbond 1 2 (.exactly 3),.bond 0 1 (.exactly 2)]
    0 2).out == some 19
#guard (forceM (n := 3)
  [.dot 2 1 0 (.exactly (-1)),.dot 1 2 1 (.exactly 5),.bond 0 1 (.exactly 2)]
    0 2).out == some 11
#guard (forceM (n := 3)
  [.bend 0 1 2 (.exactly 0),.bond 0 1 (.exactly 1),.bond 1 2 (.closed 1 2)]
    2 0).out == none
#guard (forceM (n := 2) [.bond 0 1 (.above 3)] 1 0).out == none

assert_kernel_only forceM_steps
assert_kernel_only forceCost_bound
assert_kernel_only forceM_sound
assert_kernel_only forceM_perm
assert_kernel_only forceM_rev
assert_kernel_only forceM_self

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
