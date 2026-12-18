import TetraStereo.Combinatorics.PitField

/-! Use the three midpoints at height one even when a midpoint is
unoccupied. This common affine frame leaves only 34 scalar candidates. -/
namespace Zakharov.Family.Pit
open Ten LiftZ
def shift (r : Q) : Q := (r.1+r.2.1-r.2.2.1,r.1,r.2.1,r.2.2.2)

def scan (r : Q) (k : Fin 3) (level : ℕ) :=
  model9.any fun p => (match level with
    | 0 => decide (p 2 = 0 ∧ axis k p = 0)
    | 1 => decide (p 2 = 0 ∧ 2 ≤ axis k p)
    | _ => decide (3 ≤ axis k p + p 2)) && good (shift r) p

def test (r : Q) (k : Fin 3) := scan r k 0 && scan r k 1 && scan r k 2

def admissible (r : Q) :=
  !(r.1 == r.2.1 && r.1 == r.2.2.1 && r.1 == r.2.2.2) &&
  test r 0 && test r 1 && test r 2

def choices : List Q := [
  (0,1,1,0),(0,1,2,0),(0,2,1,0),(1,0,1,0),(1,0,2,0),(1,1,0,0),
  (1,1,1,0),(1,1,1,2),(1,1,2,1),(1,1,2,2),(1,2,0,0),(1,2,1,1),
  (1,2,1,2),(1,2,2,1),(1,2,2,2),(1,2,3,3),(1,3,2,3),(2,0,1,0),
  (2,1,0,0),(2,1,1,1),(2,1,1,2),(2,1,2,1),(2,1,2,2),(2,1,3,3),
  (2,2,1,1),(2,2,1,2),(2,2,2,1),(2,2,2,3),(2,2,3,3),(2,3,1,3),
  (2,3,2,3),(3,1,2,3),(3,2,1,3),(3,2,2,3)]

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
theorem screened : ∀ a b c d : Fin 4,
    let r : Q := (a.val,b.val,c.val,d.val)
    admissible r → r ∈ choices := by decide +kernel

def last (r s : Q) : Q :=
  (3-r.1-s.1,3-r.2.1-s.2.1,3-r.2.2.1-s.2.2.1,3-r.2.2.2-s.2.2.2)

theorem three {r s t : Q} (hr : r ∈ choices) (hs : s ∈ choices)
    (ht : t ∈ choices) (e : adds r s t) :
    ∃ k, Perm (shift r) (shift s) (shift t) k := by
  have ok : (choices.all fun a => choices.all fun b =>
      !(choices.contains (last a b)) ||
        decide (∃ k, Perm (shift a) (shift b) (shift (last a b)) k)) = true := by
    decide +kernel
  have et : last r s = t := by
    simp only [adds,Bool.and_eq_true,beq_iff_eq] at e
    simp only [last,Prod.ext_iff]
    omega
  have g := List.all_eq_true.mp (List.all_eq_true.mp ok r hr) s hs
  simpa [et,ht] using g

assert_kernel_only screened
assert_kernel_only three
end Zakharov.Family.Pit
