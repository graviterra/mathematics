import TetraStereo.Combinatorics.BoxClosed
import Mathlib.Tactic.NormNum

/-! Arithmetic part of the worked two-block example. The overlap masses
1/2 and 1/3 and direct-product decomposition are the inputs. The ranks
of the pair space and its independent matrix box are outputs. -/
namespace Graviterra.BoxTree.Example

/-- Regression for the four initial diagonals, including both ends of
 each row. The first two rows alone would miss ordering mistakes. -/
theorem firstDigits : (List.range 10).map diagonal =
    [(0,0),(0,1),(1,0),(0,2),(1,1),(2,0),(0,3),(1,2),(2,1),(3,0)] := by
  rfl


def cap : Caps := fun _ => 1

def tests : Tests
  | 0 => (.times (.num 2) (.var 0), .num 1)
  | 1 => (.num 1, .times (.num 2) (.var 0))
  | 2 => (.times (.num 3) (.var 1), .num 1)
  | 3 => (.num 1, .times (.num 3) (.var 1))
  | 4 => (.plus (.var 0) (.var 1), .var 2)
  | 5 => (.var 2, .plus (.var 0) (.var 1))
  | 6 => (.times (.var 2) (.var 2), .var 3)
  | _+7 => (.var 3, .times (.var 2) (.var 2))

private noncomputable def sample : Table
  | 0 => 1/2
  | 1 => 1/3
  | 2 => 5/6
  | _+3 => 25/36

theorem feasible : Feasible cap tests := by
  intro n
  refine ⟨sample, ?_, ?_⟩
  · rintro (_|_|_|i) <;> norm_num [cap,sample]
  · rintro (_|_|_|_|_|_|_|j) _ <;> norm_num [tests,Poly.read,sample]

/-- Any simultaneous solution, independently of the selected digits,
gives the same answer to the matrix box test. -/
theorem forced (x : Table) (h : Solution cap tests x) :
    x 2 = 5/6 ∧ x 3 = 25/36 := by
  have f : x 2 = 5/6 := by
    have a := h.2 0
    have b := h.2 1
    have c := h.2 2
    have d := h.2 3
    have e := h.2 4
    have g := h.2 5
    norm_num [tests,Poly.read] at a b c d e g
    linarith
  have lt : x 2 * x 2 ≤ x 3 := h.2 6
  have gt : x 3 ≤ x 2 * x 2 := h.2 7
  exact ⟨f,by rw [le_antisymm gt lt,f]; norm_num⟩

theorem selected :
    chosen cap tests feasible 2 = 5/6 ∧ chosen cap tests feasible 3 = 25/36 :=
  forced _ (solves cap tests feasible)

/-- Even adding just one false upper bound on the product forces a
finite rejection by the rational box search. -/
def wrong : Tests
  | 0 => (.times (.num 2) (.var 3), .num 1)
  | i+1 => tests i

theorem falseHalfRejected : ∃ n, ¬ alive cap wrong n := by
  by_contra! h
  obtain ⟨x,b,p⟩ := (complete cap wrong).2 h
  obtain ⟨_,bad⟩ := forced x ⟨b,fun j => p (j+1)⟩
  have q := p 0
  norm_num [wrong,Poly.read,bad] at q

#print axioms firstDigits
#print axioms selected
#print axioms falseHalfRejected
end Graviterra.BoxTree.Example
