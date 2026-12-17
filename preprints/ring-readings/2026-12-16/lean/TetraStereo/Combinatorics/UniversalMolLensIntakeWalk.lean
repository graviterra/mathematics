import TetraStereo.Combinatorics.UniversalMolLensIntakeSyntax

/-!
# Materialize one graph from the shared token stream

Branch-stack operations, component breaks and bond markers are fixed
local transitions. Atom insertion and ring handling can traverse lists.
Their charge is explicit at each actual transition of the public parser.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake

open OneCenter HexagonCage.Runtime

structure Edits where
  atom : ParseState → AtomSpec → ℕ
  ring : ParseState → ℕ → ℕ

variable (cost : Edits)

def editM (st : ParseState) : Token → Meter (Except ParserError ParseState)
  | .dot => unitOp (.ok {st with current? := none,pendingBond? := none})
  | .start => unitOp st.pushBranch
  | .stop => unitOp st.popBranch
  | .atom a => ⟨.ok (st.addAtom a),cost.atom st a + 1⟩
  | .bond k => unitOp (.ok {st with pendingBond? := some k})
  | .ring d => ⟨st.handleRingDigit d,cost.ring st d + 1⟩
  | .fail e => unitOp (.error e)

def graphM : List Token → ParseState → Meter (Except ParserError ParseState)
  | [], st => unitOp (.ok st)
  | t::ts, st => (editM cost st t).next fun
    | .error e => unitOp (.error e)
    | .ok next => graphM ts next

theorem graphM_out (n : ℕ) (cs : Chars) (st : ParseState) :
    (graphM cost (lexM n cs).out st).out = parseCharsFuel n cs st := by
  induction n generalizing cs st with
  | zero => rfl
  | succ n ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [parseCharsFuel.eq_def]
      by_cases d : c = '.'
      · subst c
        simp [lexM,Meter.localOp,graphM,editM,Meter.next,unitOp,ih]
      by_cases a : c = '('
      · subst c
        simp [lexM,Meter.localOp,graphM,editM,Meter.next,unitOp]
        cases st.pushBranch <;> simp only [ih] <;> rfl
      by_cases b : c = ')'
      · subst c
        simp [lexM,Meter.localOp,graphM,editM,Meter.next,unitOp]
        cases st.popBranch <;> simp only [ih] <;> rfl
      split <;> try solve | simp only [List.cons.injEq,d,a,b,false_and] at * <;> contradiction
      simp only [Nat.succ.injEq] at *
      subst_vars
      simp [lexM,Meter.next,atomM_out]
      cases parseAtomToken? (c::cs) with
      | some v =>
        obtain ⟨x,r⟩ := v
        simp only [Meter.localOp,graphM,editM,Meter.next,ih]
      | none =>
        cases parseBondToken? c with
        | some _ => simp only [Meter.localOp,graphM,editM,Meter.next,unitOp,ih]
        | none =>
          cases parseRingToken? (c::cs) with
          | some v =>
            obtain ⟨k,r⟩ := v
            simp only [Meter.localOp,graphM,editM,Meter.next]
            generalize ParseState.handleRingDigit _ k = res
            cases res <;> simp only [ih] <;> rfl
          | none => rfl


def editCharge (st : ParseState) : Token → ℕ
  | .atom a => cost.atom st a
  | .ring d => cost.ring st d
  | _ => 0

def paidEdits : List Token → ParseState → ℕ
  | [], _ => 0
  | t::ts, st => editCharge cost st t +
    match (editM cost st t).out with
    | .error _ => 0
    | .ok next => paidEdits ts next

theorem graphM_steps (ts : List Token) (st : ParseState) :
    (graphM cost ts st).steps ≤ 1+2*ts.length+paidEdits cost ts st := by
  induction ts generalizing st with
  | nil => exact le_rfl
  | cons t ts ih =>
    have ec : (editM cost st t).steps = editCharge cost st t + 1 := by cases t <;> rfl
    simp only [graphM,Meter.next,List.length_cons,paidEdits,ec]
    cases (editM cost st t).out with
    | error e => simp only [unitOp]; omega
    | ok u => have := ih u; dsimp only; omega

assert_kernel_only graphM_out
assert_kernel_only graphM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake
