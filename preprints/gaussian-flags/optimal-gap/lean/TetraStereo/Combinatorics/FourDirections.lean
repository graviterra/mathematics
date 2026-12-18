import Std

/-! A finite incidence certificate. Each matrix is stored as four
columns of thirteen integers. Labels are the nonzero three-bit words. -/
namespace Graviterra.FourDirections

abbrev Col := List Int
abbrev Block := List Col
def positive : List Block := [
  [[-1,-1,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,1,0,-1,-1,0,-1,0,0],
   [0,0,0,0,0,0,0,0,1,0,0,-1,0],
   [0,0,0,0,0,-1,0,0,0,0,0,0,-1]],
  [[1,0,-1,-1,0,-1,-1,-1,0,-1,0,0,-1],
   [0,1,-1,0,-1,0,0,0,0,0,1,0,0],
   [0,0,0,0,1,0,0,0,0,0,0,1,0],
   [0,-1,0,0,0,0,0,0,0,-1,0,0,0]],
  [[1,0,0,0,0,0,0,0,0,-1,0,0,0],
   [0,0,-1,0,0,0,-1,0,0,0,0,0,0],
   [0,0,0,-1,0,0,0,-1,0,0,0,0,0],
   [0,0,0,0,-1,0,0,0,-1,0,0,0,0]],
  [[0,-1,1,0,1,1,0,-1,-1,0,-1,0,0],
   [0,0,0,-1,0,0,0,-1,0,0,-1,-1,-1],
   [-1,0,1,1,0,0,1,1,0,1,0,0,1],
   [1,0,0,0,0,0,0,0,0,0,0,0,0]],
  [[0,1,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,1,0,0,0,0,0,0,0,0,0,0],
   [0,0,0,1,0,0,0,0,0,0,0,0,0],
   [0,0,0,0,1,0,0,0,0,0,0,0,0]],
  [[0,0,0,0,0,1,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,1,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,1,0,0,0,0,0],
   [0,0,0,0,0,0,0,0,1,0,0,0,0]],
  [[0,0,0,0,0,0,0,0,0,1,0,0,0],
   [0,0,0,0,0,0,0,0,0,0,1,0,0],
   [0,0,0,0,0,0,0,0,0,0,0,1,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,1]]]

def negative : List Block := [
  [[0,-1,-1,0,0,0,0,0,0,1,0,0,0],
   [0,0,1,-1,0,0,0,0,0,0,1,0,0],
   [0,0,1,-1,-1,0,0,0,0,0,0,1,0],
   [0,0,0,-1,0,0,0,0,0,0,0,0,1]],
  [[0,0,0,0,0,0,-1,0,0,1,0,0,0],
   [0,0,0,0,0,0,1,-1,0,0,1,0,0],
   [0,0,0,0,0,0,1,-1,1,0,0,1,0],
   [0,0,0,0,0,-1,0,-1,0,0,0,0,1]],
  [[0,1,0,0,0,1,0,0,0,0,0,0,0],
   [0,-1,-1,0,0,0,1,0,0,0,0,0,0],
   [0,-1,0,-1,0,0,0,1,0,0,0,0,0],
   [0,-2,0,0,-1,0,0,0,1,0,0,0,0]],
  [[1,-1,-1,0,0,0,1,0,0,1,0,0,0],
   [0,0,1,1,0,0,-1,-1,0,0,1,0,0],
   [0,0,1,1,-1,0,-1,-1,1,0,0,1,0],
   [0,0,0,1,0,-1,0,-1,0,0,0,0,1]],
  [[1,0,0,0,0,1,0,0,0,0,0,0,0],
   [1,0,0,0,0,0,1,0,0,0,0,0,0],
   [1,0,0,0,0,0,0,1,0,0,0,0,0],
   [0,0,0,0,0,0,0,0,1,0,0,0,0]],
  [[-1,1,0,0,0,0,0,0,0,0,0,0,0],
   [0,0,1,0,0,0,0,0,0,0,0,0,0],
   [0,0,0,1,0,0,0,0,0,0,0,0,0],
   [0,0,0,0,1,0,0,0,0,0,0,0,0]],
  [[1,0,0,0,0,0,0,0,0,1,0,0,0],
   [0,0,0,0,0,0,0,0,0,0,1,0,0],
   [0,0,0,0,0,0,0,0,0,0,0,1,0],
   [0,0,0,0,0,0,0,0,0,0,0,0,1]]]

def shape (a : List Block) : Bool :=
  a.length == 7 && a.all (fun m => m.length == 4 && m.all (fun v => v.length == 13))

def pairing (p u : Nat) : List (List Int) :=
  (negative[u]!).map (fun b => (positive[p]!).map (fun a => (b.zipWith (· * ·) a).sum))

def parity (p u : Nat) : Nat :=
  let k := (p+1) &&& (u+1)
  (k % 2 + (k / 2) % 2 + (k / 4) % 2) % 2

def minor3 (a b c d e f g h i : Int) :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def det4 (w : List (List Int)) : Int :=
  match w with
  | [[a,b,c,d],[e,f,g,h],[i,j,k,l],[m,n,o,p]] =>
    a*minor3 f g h j k l n o p - b*minor3 e g h i k l m o p +
    c*minor3 e f h i j l m n p - d*minor3 e f g i j k m n o
  | _ => 0

def zeros : List (List Int) := List.replicate 4 (List.replicate 4 0)

def check (p u : Nat) : Bool :=
  if parity p u = 0 then pairing p u == zeros
  else (det4 (pairing p u)).natAbs == 1

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

theorem shapes : shape positive = true ∧ shape negative = true := by decide +kernel

theorem incidence (p u : Fin 7) :
    (parity p.val u.val = 0 → pairing p.val u.val = zeros) ∧
    (parity p.val u.val ≠ 0 → (det4 (pairing p.val u.val)).natAbs = 1) := by
  have good : (List.range 7).all (fun i => (List.range 7).all (check i)) = true := by
    decide +kernel
  have b := List.all_eq_true.mp (List.all_eq_true.mp good p.val
    (List.mem_range.mpr p.isLt)) u.val (List.mem_range.mpr u.isLt)
  unfold check at b
  split at b <;> simp_all

#print axioms shapes
#print axioms incidence

end Graviterra.FourDirections
