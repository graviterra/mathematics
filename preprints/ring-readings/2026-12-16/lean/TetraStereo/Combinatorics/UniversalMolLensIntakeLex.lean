import TetraStereo.Combinatorics.UniversalMolLensIntakeToken

/-!
# A shared token stream for syntax admission and graph materialization

The public parser scans characters separately for syntax checking and
graph construction. These phases consume identical tokens. Keeping a
parse error as a final token preserves the original order of failures.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake

open OneCenter HexagonCage.Runtime

inductive Token where
  | dot
  | start
  | stop
  | atom (a : AtomSpec)
  | bond (k : ParsedBondKind)
  | ring (d : ℕ)
  | fail (e : ParserError)

def lexM : ℕ → Chars → Meter (List Token)
  | 0, _ => unitOp [.fail "parser fuel exhausted"]
  | _+1, [] => unitOp []
  | n+1, '.'::cs => (lexM n cs).localOp (Token.dot :: ·)
  | n+1, '('::cs => (lexM n cs).localOp (Token.start :: ·)
  | n+1, ')'::cs => (lexM n cs).localOp (Token.stop :: ·)
  | n+1, c::cs => (atomM (c::cs)).next fun
    | some (a,r) => (lexM n r).localOp (Token.atom a :: ·)
    | none =>
      match parseBondToken? c with
      | some k => (lexM n cs).localOp (Token.bond k :: ·)
      | none =>
        match parseRingToken? (c::cs) with
        | some (d,r) => (lexM n r).localOp (Token.ring d :: ·)
        | none => unitOp [.fail "unrecognized OpenSMILES token"]

theorem lex_length (n : ℕ) (cs : Chars) : (lexM n cs).out.length ≤ n+1 := by
  induction n generalizing cs with
  | zero => exact le_rfl
  | succ n ih =>
    cases cs with
    | nil => simp [lexM,unitOp]
    | cons c cs =>
      by_cases d : c = '.'
      · subst c; exact Nat.succ_le_succ (ih cs)
      by_cases a : c = '('
      · subst c; exact Nat.succ_le_succ (ih cs)
      by_cases b : c = ')'
      · subst c; exact Nat.succ_le_succ (ih cs)
      simp [lexM,Meter.next]
      cases (atomM (c::cs)).out with
      | some v =>
        obtain ⟨a,r⟩ := v
        exact Nat.succ_le_succ (ih r)
      | none =>
        cases parseBondToken? c with
        | some _ => exact Nat.succ_le_succ (ih cs)
        | none =>
          cases parseRingToken? (c::cs) with
          | some v =>
            obtain ⟨d,r⟩ := v
            exact Nat.succ_le_succ (ih r)
          | none => simp [unitOp]

theorem lex_steps (n : ℕ) (cs : Chars) (m : ℕ) (le : cs.length ≤ m) :
    (lexM n cs).steps ≤ 1+n*(8*m+21) := by
  induction n generalizing cs with
  | zero => simp [lexM,unitOp]
  | succ n ih =>
    rw [Nat.succ_mul]
    cases cs with
    | nil => simp [lexM,unitOp]
    | cons c cs =>
      have shorter := ih cs (by simp only [List.length_cons] at le; omega)
      by_cases d : c = '.'
      · subst c; simp only [lexM,Meter.localOp]; omega
      by_cases a : c = '('
      · subst c; simp only [lexM,Meter.localOp]; omega
      by_cases b : c = ')'
      · subst c; simp only [lexM,Meter.localOp]; omega
      simp [lexM,Meter.next,atomM_out]
      have w := atomM_steps (c::cs)
      cases e : parseAtomToken? (c::cs) with
      | some v =>
        obtain ⟨a,r⟩ := v
        have z := ih r ((parseAtomToken?_rest_length_lt e).le.trans le)
        simp only [Meter.localOp]
        omega
      | none =>
        cases parseBondToken? c with
        | some _ => simp only [Meter.localOp]; omega
        | none =>
          cases er : parseRingToken? (c::cs) with
          | some v =>
            obtain ⟨d,r⟩ := v
            have z := ih r ((parseRingToken?_rest_length_lt er).le.trans le)
            simp only [Meter.localOp]
            omega
          | none => simp only [unitOp]; omega

assert_kernel_only lex_length
assert_kernel_only lex_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake
