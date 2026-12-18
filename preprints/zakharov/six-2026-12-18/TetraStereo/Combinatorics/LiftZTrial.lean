import TetraStereo.Combinatorics.LiftZMarginal
/-! Four anchors determine a projected coordinate. Only sixteen choices
survive the extremal sites required by the three ground marginals. -/
namespace Zakharov.Family.LiftZ
open Ten
abbrev Q := ℤ × ℤ × ℤ × ℤ

def eval (r : Q) (p : Point) :=
  r.1 + (r.2.1-r.1)*p 0 + (r.2.2.1-r.1)*p 1 + (r.2.2.2-r.1)*(p 2-1)

def good (r : Q) (p : Point) := decide (0 ≤ eval r p ∧ eval r p ≤ 3)
def extreme (r : Q) (k : Fin 3) (b : Bool) :=
  model9.any fun p => decide (p 2 = 0) &&
    (if b then decide (3 ≤ axis k p) else decide (axis k p = 0)) && good r p

def passes (r : Q) := !(r.1 == r.2.1 && r.1 == r.2.2.1 && r.1 == r.2.2.2) &&
  good r ![2,0,1] && good r ![0,2,1] &&
  (extreme r 0 true && extreme r 1 true && extreme r 2 true) &&
  (extreme r 0 false && extreme r 1 false && extreme r 2 false)

def candidates : List Q := [
  (0,0,1,0),(0,1,0,0),(0,1,1,1),(1,1,1,0),(1,1,1,2),(1,1,2,2),
  (1,2,1,2),(1,2,2,3),(2,1,1,0),(2,1,2,1),(2,2,1,1),(2,2,2,1),
  (2,2,2,3),(3,2,2,2),(3,2,3,3),(3,3,2,3)]

set_option maxHeartbeats 6000000 in
theorem trials : ∀ a b c d : Fin 4,
    let r : Q := (a.val,b.val,c.val,d.val)
    passes r → r ∈ candidates := by decide +kernel

def zrow : Q := (1,1,1,2)
def col (k : Fin 3) : Q := ![(0,1,0,0),(0,0,1,0),(2,1,1,0)] k
def other (k : Fin 3) : Q := ![(2,1,2,1),(2,2,1,1),(0,1,1,1)] k
def adds (r s t : Q) :=
  r.1+s.1+t.1 == 3 && r.2.1+s.2.1+t.2.1 == 3 &&
  r.2.2.1+s.2.2.1+t.2.2.1 == 3 && r.2.2.2+s.2.2.2+t.2.2.2 == 3

def Perm (r s t : Q) (k : Fin 3) :=
  let a := col k
  let b := zrow
  let c := other k
  (r=a ∧ s=b ∧ t=c) ∨ (r=b ∧ s=c ∧ t=a) ∨ (r=c ∧ s=a ∧ t=b) ∨
  (r=b ∧ s=a ∧ t=c) ∨ (r=a ∧ s=c ∧ t=b) ∨ (r=c ∧ s=b ∧ t=a)
set_option synthInstance.maxSize 2000 in
instance (r s t : Q) (k : Fin 3) : Decidable (Perm r s t k) := by unfold Perm; dsimp; infer_instance

set_option maxHeartbeats 4000000 in
theorem triple {r s t : Q} (hr : r ∈ candidates) (hs : s ∈ candidates)
    (ht : t ∈ candidates) (e : adds r s t) : ∃ k, Perm r s t k := by
  have ok : (candidates.all fun a => candidates.all fun b => candidates.all fun c =>
      !adds a b c || decide (∃ k, Perm a b c k)) = true := by decide +kernel
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok r hr) s hs) t ht
  simpa [e] using g

assert_kernel_only triple
assert_kernel_only trials
end Zakharov.Family.LiftZ
