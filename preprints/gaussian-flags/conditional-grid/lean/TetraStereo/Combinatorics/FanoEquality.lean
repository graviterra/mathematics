import Mathlib.Data.List.Infix
import Mathlib.Tactic.Abel

/-! Two calculations for the classification of minimum total line cost.
No commutativity is assumed for the coordinate maps. -/
namespace Graviterra.FanoEquality

/-- Substitute B from the D equation into the E equation and evaluate on F.
The arguments are values, for instance cq means C(Q(a)). -/
theorem split_double {H : Type*} [AddCommGroup H]
    (a b c p cq r cs bt cu l : H)
    (dcol : b + (a+p) + cq = 0)
    (ecol : b + r + (c+cs) = 0)
    (fcol : bt + a + (c+cu) = l) :
    l + (-p) + (-cq) + r + cs + (-bt) + (-cu) = a+a := by
  calc
    _ = a+a +
      (l - (bt + a + (c+cu))) + (b+r+(c+cs)) - (b+(a+p)+cq) := by abel
    _ = _ := by rw [fcol,dcol,ecol]; abel

abbrev Vec := ℤ × ℤ × ℤ
def det (a b c : Vec) : ℤ :=
  a.1 * (b.2.1*c.2.2 - b.2.2*c.2.1) -
  a.2.1 * (b.1*c.2.2 - b.2.2*c.1) +
  a.2.2 * (b.1*c.2.1 - b.2.1*c.1)

/-- 0 is the ordinary lift, 1..6 are P,Q,R,S,T,U. -/
def cols (i : ℕ) : List Vec :=
  [(1,0,0),(0,1,0),(0,0,1),
   (1,if i=1 then -1 else 1,if i=2 then 2 else 0),
   (1,if i=3 then 2 else 0,if i=4 then -1 else 1),
   (if i=5 then 2 else 0,1,if i=6 then -1 else 1),
   (1,1,1)]

def triples : List Vec → List (Vec × Vec × Vec)
  | [] => []
  | a::tail => (tail.tails.flatMap fun u =>
      match u with
      | [] => []
      | b::t => t.map fun c => (a,b,c)) ++ triples tail

def determinants (i : ℕ) :=
  (triples (cols i)).map fun (a,b,c) => (det a b c).natAbs

def verify (i : ℕ) : Bool :=
  let ds := determinants i
  ds.length == 35 && ds.count 1 == 28 && ds.count 2 == 1 && ds.count 0 == 6 &&
    ((determinants 0).zip ds).all (fun p => p.1 % 2 == p.2 % 2)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem seven_patterns : (List.range 7).all verify = true := by decide +kernel

end Graviterra.FanoEquality
#print axioms Graviterra.FanoEquality.split_double
#print axioms Graviterra.FanoEquality.seven_patterns
