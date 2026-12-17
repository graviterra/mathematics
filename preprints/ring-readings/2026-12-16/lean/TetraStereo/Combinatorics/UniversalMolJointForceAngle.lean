import TetraStereo.Combinatorics.UniversalMolJointForceBase

/-!
# A forced squared chord from a dot or bend row

For a dot row the two adjacent squared lengths suffice. For a cosine
row use exact lengths, since the product of the two norms enters the
cosine law. Each matching row can inspect the full original list for
both sides, including rows that occur later.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open HexagonStrip HexagonCage.Runtime
open scoped InnerProductSpace

namespace DistanceRows
variable {n : ℕ}

private def chord (dot : Bool) (q : ℚ) : Option ℚ → Option ℚ → Option ℚ
  | some u,some v =>
    some (if dot then u + v - 2*q else u^2 + v^2 - 2*q*(u*v))
  | _,_ => none

private def triangleM (cs : List (Constraint (Fin n))) (dot : Bool)
    (a x b : Fin n) (d : Band) :=
  (unitOp (fixed d)).next fun o =>
    match o with
    | none => unitOp none
    | some q => (sideM cs dot a x).both (sideM cs dot b x) (chord dot q)

private def triangleCost (m : ℕ) (a x b : Fin n) (d : Band) :=
  1 + (match fixed d with
    | none => 1
    | some _ => sideCost m a x + sideCost m b x + 1) + 1

private theorem triangleM_steps (cs : List (Constraint (Fin n))) (dot : Bool)
    (a x b : Fin n) (d : Band) :
    (triangleM cs dot a x b d).steps = triangleCost cs.length a x b d := by
  cases h : fixed d <;>
    simp only [triangleM,unitOp,Meter.next,Meter.both,h,sideM_steps,triangleCost]

private theorem triangleCost_bound (m : ℕ) (a x b : Fin n) (d : Band) :
    triangleCost m a x b d ≤ 4*m + 5 := by
  unfold triangleCost
  cases fixed d with
  | none => change 1 + 1 + 1 ≤ 4*m + 5; omega
  | some =>
    change 1 + (sideCost m a x + sideCost m b x + 1) + 1 ≤ 4*m + 5
    unfold sideCost loop
    split_ifs <;> omega

private theorem triangleM_sound (cs : List (Constraint (Fin n))) (dot : Bool)
    (a x b : Fin n) (d : Band) (p : Fin n → V) (hp : Realizes cs p)
    (ok : if dot then d.contains ⟪p a-p x,p b-p x⟫_ℝ else Bend d (p a-p x) (p b-p x))
    {r : ℚ} (h : (triangleM cs dot a x b d).out = some r) :
    ‖p a-p b‖^2 = (r : ℝ) := by
  cases hq : fixed d with
  | none => simp [triangleM,Meter.next,unitOp,hq] at h
  | some q =>
    simp only [triangleM,Meter.next,unitOp,hq,Meter.both] at h
    cases hu : (sideM cs dot a x).out with
    | none => simp [hu,chord] at h
    | some u =>
      cases hv : (sideM cs dot b x).out with
      | none => simp [hu,hv,chord] at h
      | some v =>
        rw [hu,hv,chord] at h
        have left := sideM_sound cs dot a x p hp hu
        have right := sideM_sound cs dot b x p hp hv
        rw [← Option.some.inj h,← sub_sub_sub_cancel_right (p a) (p b) (p x),
          norm_sub_sq_real]
        cases dot with
        | true =>
          have inner := fixed_sound hq (x := ⟪p a-p x,p b-p x⟫_ℝ) ok
          simp only [if_true] at left right
          simp only [if_true,left,right,inner,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,
            Rat.cast_ofNat]
          ring
        | false =>
          change Bend d (p a-p x) (p b-p x) at ok
          have inner := (div_eq_iff ok.1.ne').mp (fixed_sound hq ok.2)
          simp only [Bool.false_eq_true,if_false] at left right
          rw [inner,left,right]
          simp only [Bool.false_eq_true,if_false]
          push_cast
          ring

private theorem triangleM_perm {cs ds : List (Constraint (Fin n))} (h : cs.Perm ds)
    (dot : Bool) (a x b : Fin n) (d : Band) :
    (triangleM cs dot a x b d).out = (triangleM ds dot a x b d).out := by
  cases hd : fixed d <;> simp only [triangleM,unitOp,Meter.next,Meter.both,hd,sideM_perm h]

def angleM (cs : List (Constraint (Fin n))) (i j : Fin n) :
    Constraint (Fin n) → Meter (Option ℚ)
  | .dot a x b d => if pair i j a b then triangleM cs true a x b d else unitOp none
  | .bend a x b d => if pair i j a b then triangleM cs false a x b d else unitOp none
  | _ => unitOp none

def angleCost (m : ℕ) (i j : Fin n) : Constraint (Fin n) → ℕ
  | .dot a x b d | .bend a x b d =>
    if pair i j a b then triangleCost m a x b d else 1
  | _ => 1

theorem angleM_steps (cs : List (Constraint (Fin n))) (i j : Fin n)
    (c : Constraint (Fin n)) : (angleM cs i j c).steps = angleCost cs.length i j c := by
  cases c <;> simp only [angleM,angleCost,unitOp] <;> split <;>
    simp only [triangleM_steps]

theorem angleCost_bound (m : ℕ) (i j : Fin n) (c : Constraint (Fin n)) :
    angleCost m i j c ≤ 4*m + 5 := by
  cases c <;> simp only [angleCost] <;> first | omega | (split; exact triangleCost_bound ..; omega)

theorem angleM_sound (cs : List (Constraint (Fin n))) (i j : Fin n)
    (p : Fin n → V) (hp : Realizes cs p) (c : Constraint (Fin n)) (ok : c.Holds p)
    {r : ℚ} (h : (angleM cs i j c).out = some r) : ‖p i-p j‖^2 = (r : ℝ) := by
  cases c with
  | dot a x b d =>
    rw [angleM] at h
    split at h
    · rename_i hit
      rw [pair_norm p hit]
      exact triangleM_sound cs true a x b d p hp ok h
    contradiction
  | bend a x b d =>
    rw [angleM] at h
    split at h
    · rename_i hit
      rw [pair_norm p hit]
      exact triangleM_sound cs false a x b d p hp ok h
    contradiction
  | bond | nonbond | hand | alkene | disjoint => contradiction

theorem angleM_perm {cs ds : List (Constraint (Fin n))} (h : cs.Perm ds)
    (i j : Fin n) (c : Constraint (Fin n)) :
    (angleM cs i j c).out = (angleM ds i j c).out := by
  cases c <;> simp only [angleM] <;> split <;> first | rfl | exact triangleM_perm h ..

theorem angleM_rev (cs : List (Constraint (Fin n))) (i j : Fin n)
    (c : Constraint (Fin n)) : (angleM cs i j c).out = (angleM cs j i c).out := by
  cases c <;> simp only [angleM,pair_rev i j]

assert_kernel_only angleM_steps
assert_kernel_only angleCost_bound
assert_kernel_only angleM_sound
assert_kernel_only angleM_perm
assert_kernel_only angleM_rev

end DistanceRows

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
