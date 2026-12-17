import TetraStereo.Combinatorics.UniversalMolEditRing

/-!
# A graph pass without external transition prices

The concrete pass computes both the state and its cost from tokens.
Equality to the callback implementation holds for the entire Meter,
including errors. Summing the bound at the *actual prefix length* gives
a quadratic token bound without assuming that the input is valid.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Graph

open OneCenter HexagonCage.Runtime

def prices : Edits where
  atom st a := (insertM st a).steps
  ring st d := (ringM st d).steps

def stepM (st : ParseState) : Token → Meter (Except ParserError ParseState)
  | .dot => unitOp (.ok {st with current? := none,pendingBond? := none})
  | .start => unitOp st.pushBranch
  | .stop => unitOp st.popBranch
  | .atom a => (insertM st a).localOp Except.ok
  | .bond k => unitOp (.ok {st with pendingBond? := some k})
  | .ring d => (ringM st d).localOp id
  | .fail e => unitOp (.error e)

theorem stepM_eq (st : ParseState) (t : Token) : stepM st t = editM prices st t := by
  cases t <;> simp only [stepM,editM,Meter.localOp,prices,insertM_out,ringM_out,id]

def walkM : List Token → ParseState → Meter (Except ParserError ParseState)
  | [], st => unitOp (.ok st)
  | t::ts, st => (stepM st t).next fun
    | .error e => unitOp (.error e)
    | .ok next => walkM ts next

theorem walkM_eq (ts : List Token) (st : ParseState) :
    walkM ts st = graphM prices ts st := by
  induction ts generalizing st with
  | nil => rfl
  | cons t ts ih =>
    simp only [walkM,graphM,stepM_eq,Meter.next]
    cases (editM prices st t).out <;> simp only [ih]

theorem walkM_out (fuel : ℕ) (cs : Chars) (st : ParseState) :
    (walkM (lexM fuel cs).out st).out = parseCharsFuel fuel cs st := by
  rw [walkM_eq,graphM_out]

theorem charge_le {st : ParseState} {n : ℕ} (h : Sized st n) (t : Token) :
    editCharge prices st t ≤ 16*n+50 := by
  cases t with
  | atom a => exact insertM_steps h a
  | ring d => exact ringM_steps h d
  | _ => exact Nat.zero_le _

theorem paid_suffix {st : ParseState} {n : ℕ} (h : Sized st n) (ts : List Token) :
    paidEdits prices ts st ≤ ts.length * (16*n + 8*ts.length + 42) := by
  induction ts generalizing n st with
  | nil => simp [paidEdits]
  | cons t ts ih =>
    have recurrence : (ts.length+1)*(16*n + 8*(ts.length+1) + 42) =
        16*n+50 + ts.length*(16*(n+1) + 8*ts.length + 42) := by ring
    rw [paidEdits,List.length_cons,recurrence]
    apply Nat.add_le_add (charge_le h t)
    cases e : (editM prices st t).out with
    | error => exact Nat.zero_le _
    | ok u => exact ih (h.edit prices t e)

theorem paidEdits_prefix (ts : List Token) :
    paidEdits prices ts {} ≤ ts.length * (8*ts.length + 42) := by
  simpa using paid_suffix empty_sized ts

theorem paidEdits_le (ts : List Token) :
    paidEdits prices ts {} ≤ ts.length * (16*ts.length + 50) :=
  (paidEdits_prefix ts).trans (Nat.mul_le_mul_left _ (by omega))

theorem walkM_steps (ts : List Token) :
    (walkM ts {}).steps ≤ 1 + ts.length * (8*ts.length + 44) := by
  rw [walkM_eq]
  apply (graphM_steps prices ts {}).trans
  apply (Nat.add_le_add_left (paidEdits_prefix ts) _).trans
  exact le_of_eq (by ring)

assert_kernel_only stepM_eq
assert_kernel_only walkM_eq
assert_kernel_only walkM_out
assert_kernel_only paidEdits_prefix
assert_kernel_only paidEdits_le
assert_kernel_only walkM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Graph
