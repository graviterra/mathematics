import TetraStereo.Combinatorics.UniversalMolJointChordMeet

/-!
# Exact intersection of all measured triangle equations

The state has bounded size. It represents the real line, one quadratic
locus, one rational point, or the empty set. All tests are over the
rationals. Neither root of an isolated nonsquare needs approximation.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
open HexagonStrip HexagonCage HexagonCage.Runtime Atlas Atlas.Height

inductive Fiber where
  | any
  | curve (e : Equation)
  | one (q : ℚ)
  | empty
  deriving DecidableEq, Repr

def Fiber.Allows (d : ℝ) : Fiber → Prop
  | .any => True
  | .curve e => e.Holds d
  | .one q => d = q
  | .empty => False

def Fiber.cut (e : Equation) : Fiber → Fiber
  | .any => .curve e
  | .curve f =>
    if e = f then .curve e else
    let q := e.candidate f
    if e.fits q && f.fits q then .one q else .empty
  | .one q => if e.fits q then .one q else .empty
  | .empty => .empty

theorem Fiber.cut_iff (e : Equation) (s : Fiber) (d : ℝ) :
    Allows d (cut e s) ↔ e.Holds d ∧ Allows d s := by
  cases s with
  | any => simp [cut,Allows]
  | empty => simp [cut,Allows]
  | one q =>
    by_cases h : e.fits q = true
    · rw [cut,if_pos h,Allows]
      exact ⟨fun a => ⟨a.symm ▸ (Equation.fits_iff _ _).mp h,a⟩,And.right⟩
    rw [cut,if_neg h,Allows,Allows]
    exact ⟨False.elim,fun ⟨a,b⟩ => h ((Equation.fits_iff _ _).mpr (b ▸ a))⟩
  | curve f =>
    by_cases eq : e = f
    · simp [cut,eq,Allows]
    change Allows d (cut e (.curve f)) ↔ e.Holds d ∧ f.Holds d
    rw [Equation.meet_iff eq]
    by_cases h : (e.fits (e.candidate f) && f.fits (e.candidate f)) = true
    · simp [cut,eq,Allows,← Bool.and_eq_true,h]
    simp [cut,eq,Allows,← Bool.and_eq_true,h]

variable {I : Type} (O : Observations I) (i j : I)

def read (v : View I) : Option Equation :=
  let D := zeroFill O
  if ((base v).all fun x => (sites v i j).all fun y => (O x y).isSome) &&
      decide (scale D v ≠ 0) then some (equation D v i j) else none

theorem read_iff (v : View I) (e : Equation) :
    read O i j v = some e ↔
      (∀ x ∈ base v, ∀ y ∈ sites v i j, (O x y).isSome = true) ∧
      scale (zeroFill O) v ≠ 0 ∧ equation (zeroFill O) v i j = e := by
  simp [read,List.all_eq_true,and_assoc]

theorem read_sound {p : I → V} (h : ∀ x y q, O x y = some q → table p x y = (q : ℝ))
    (v : View I) (e : Equation) (ok : read O i j v = some e) : e.Holds (table p i j) := by
  obtain ⟨all,nz,rfl⟩ := (read_iff O i j v e).mp ok
  suffices m : Reads (zeroFill O) v i j p from m.holds nz
  intro x hx y hy
  obtain ⟨q,eq⟩ := Option.isSome_iff_exists.mp (all x hx y hy)
  simp only [zeroFill,eq,Option.getD_some,h x y q eq]

def scan : List (View I) → Meter Fiber
  | [] => unitOp .any
  | v :: vs => (unitOp (read O i j v)).both (scan vs) fun o s =>
    match o with
    | none => s
    | some e => s.cut e

theorem scan_steps (vs : List (View I)) :
    (scan O i j vs).steps = 2*vs.length + 1 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [scan,Meter.both,unitOp,List.length_cons,ih]
    omega

theorem scan_iff (vs : List (View I)) (d : ℝ) :
    Fiber.Allows d (scan O i j vs).out ↔
      ∀ v ∈ vs, ∀ e, read O i j v = some e → e.Holds d := by
  induction vs with
  | nil => simp [scan,unitOp,Fiber.Allows]
  | cons v vs ih =>
    simp only [scan,unitOp,Meter.both,List.forall_mem_cons,← ih]
    cases h : read O i j v <;> simp [Fiber.cut_iff]

assert_kernel_only Fiber.cut_iff
assert_kernel_only read_iff
assert_kernel_only read_sound
assert_kernel_only scan_steps
assert_kernel_only scan_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Chord
