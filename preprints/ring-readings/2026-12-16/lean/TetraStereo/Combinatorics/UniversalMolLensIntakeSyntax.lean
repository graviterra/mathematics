import TetraStereo.Combinatorics.UniversalMolLensIntakeLex

/-!
# Structural syntax admission from a shared token stream
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake

open OneCenter HexagonCage.Runtime

abbrev SyntaxState := OpenSMILESSyntaxState

def admit : List Token → SyntaxState → Bool
  | [], st => st.branchStarts.isEmpty && !st.pendingBond && (st.currentPresent || st.atomsSeen == 0)
  | .dot::ts, st => st.currentPresent && !st.pendingBond &&
      admit ts { st with currentPresent := false }
  | .start::ts, st => st.currentPresent && !st.pendingBond && !st.branchNeedsAtom &&
      admit ts { st with branchStarts := st.atomsSeen :: st.branchStarts }
  | .stop::ts, st =>
    match st.branchStarts with
    | [] => false
    | a::r => st.currentPresent && !st.pendingBond && decide (a < st.atomsSeen) &&
      admit ts { st with currentPresent := true, branchStarts := r }
  | .atom _::ts, st =>
    admit ts { st with currentPresent := true, pendingBond := false, atomsSeen := st.atomsSeen+1 }
  | .bond _::ts, st => st.currentPresent && !st.pendingBond &&
      admit ts { st with pendingBond := true }
  | .ring _::ts, st => st.currentPresent && !st.branchNeedsAtom &&
      admit ts { st with pendingBond := false }
  | .fail _::_, _ => false

def admitM (ts : List Token) : Meter Bool := ⟨admit ts {},cells ts (fun _ => 1)⟩

theorem admit_eq (n : ℕ) (cs : Chars) (st : SyntaxState) :
    admit (lexM n cs).out st = openSMILESSyntaxValidFuel n cs st := by
  induction n generalizing cs st with
  | zero => rfl
  | succ n ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [openSMILESSyntaxValidFuel.eq_def]
      by_cases d : c = '.'
      · subst c; simp [lexM,Meter.localOp,admit,ih]
      by_cases a : c = '('
      · subst c; simp [lexM,Meter.localOp,admit,ih]
      by_cases b : c = ')'
      · subst c
        cases e : st.branchStarts <;>
          simp [lexM,Meter.localOp,admit,e,ih]
      split <;> try solve | simp only [List.cons.injEq,d,a,b,false_and] at * <;> contradiction
      simp only [Nat.succ.injEq] at *
      subst_vars
      simp [lexM,Meter.next,atomM_out]
      cases parseAtomToken? (c::cs) with
      | some v =>
        obtain ⟨x,r⟩ := v
        simp only [Meter.localOp,admit,ih]
      | none =>
        cases parseBondToken? c with
        | some _ => simp only [Meter.localOp,admit,ih]
        | none =>
          cases parseRingToken? (c::cs) with
          | some v =>
            obtain ⟨k,r⟩ := v
            simp only [Meter.localOp,admit,ih]
          | none => rfl

theorem admit_steps (ts : List Token) : (admitM ts).steps = 1+2*ts.length := by
  simp [admitM,cells_const,loop,mul_comm]

assert_kernel_only admit_eq
assert_kernel_only admit_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake
