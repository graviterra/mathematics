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


/-! A thirteen-dimensional model of the generators.
All additional matrices, including the coordinate transforms, are by rows. -/
abbrev Mat := List (List Int)
def size (a : Mat) (n : Nat) : Bool := a.length == n && a.all (·.length == n)
def tr (a : Mat) : Mat := (List.range (a.headD []).length).map fun i => a.map (fun r => r[i]!)
def mul (a b : Mat) : Mat :=
  let cols := (tr b)
  a.map (fun r => cols.map (fun c => (r.zipWith (· * ·) c).sum))
infixl:70 " ⋆ₘ " => mul
def unit : Mat := (List.range 13).map (fun i =>
  (List.range 13).map (fun j => if i == j then 1 else 0))

def S : Mat := [
  [0,-1,0,0,0,0,0,0,0,0,0,0,0],
  [-1,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,-1,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,-1,0,0,0,0,0,0,0,0],
  [0,0,0,-1,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,-1,0,0,0,0,0,0,0],
  [0,0,-1,0,0,0,1,0,0,0,0,0,0],
  [0,0,0,0,-1,1,0,0,1,0,0,0,0],
  [0,0,0,-1,0,1,0,1,0,0,0,0,0],
  [-1,1,0,0,0,0,0,0,0,-1,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,-1,1],
  [0,0,0,0,0,0,0,0,0,0,0,-1,0],
  [0,0,0,0,0,0,0,0,0,0,1,-1,0]]

def T : Mat := [
  [-1,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,1,0,0,0,0,0,0,0],
  [1,0,0,0,0,0,0,1,0,0,0,0,0],
  [1,0,0,0,0,0,1,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,1,0,0,0,0],
  [0,1,0,0,0,0,0,0,0,0,0,0,0],
  [1,0,0,1,0,0,0,0,0,0,0,0,0],
  [1,0,1,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,1,0,0,0,0,0,0,0,0],
  [1,0,0,0,0,0,0,0,0,0,0,0,1],
  [0,0,0,0,0,0,0,0,0,0,-1,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,-1,0],
  [1,0,0,0,0,0,0,0,0,1,0,0,0]]

def X : Mat := [
  [0,0,0,0,0,1,0,0,1,0,0,0,0],
  [0,0,0,0,0,1,0,0,0,0,1,-1,0],
  [0,0,0,0,0,-1,-1,0,0,0,-1,0,1],
  [0,0,0,0,0,-1,0,-1,0,0,0,0,1],
  [0,0,0,0,0,-1,0,0,0,-1,-1,0,1],
  [0,0,0,0,0,-1,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,-1,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,-1,0,0,0,0,0],
  [1,0,0,0,0,1,0,0,0,0,0,0,0],
  [0,0,1,0,-1,0,-1,0,0,0,0,0,0],
  [0,0,-1,1,0,0,1,-1,0,0,0,0,0],
  [0,-1,-1,1,0,-1,1,-1,0,0,0,0,0],
  [0,0,0,1,0,-1,0,-1,0,0,0,0,0]]

def K : Mat := [
  [1,-1,-1,0,0,0,1,0,0,1,0,0,0],
  [-1,0,0,0,0,0,-1,0,0,0,0,0,0],
  [-1,0,0,0,0,0,0,-1,1,0,0,0,0],
  [0,0,0,0,0,-1,1,0,-1,0,0,0,0],
  [0,0,0,0,0,0,-1,1,0,0,0,0,0],
  [0,0,0,-1,0,0,0,0,0,0,0,0,0],
  [1,-1,0,1,-1,0,0,0,0,0,0,0,0],
  [0,0,-1,0,1,0,0,0,0,0,0,0,0],
  [0,0,1,-1,0,0,0,0,0,0,0,0,0],
  [1,0,0,0,0,0,0,0,0,1,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,1,-1,0],
  [0,0,0,0,0,0,0,0,0,0,-1,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,1]]

def twiceInv : Mat := [
  [-1,-1,0,0,0,1,1,1,0,1,0,0,0],
  [-1,-1,0,0,0,1,-1,-1,-2,1,0,0,0],
  [0,0,0,0,0,-2,0,0,2,0,0,0,0],
  [0,0,0,0,0,-2,0,0,0,0,0,0,0],
  [0,0,0,0,0,-2,0,2,2,0,0,0,0],
  [1,1,-2,-2,-2,-1,-1,-1,0,-1,0,0,0],
  [1,-1,0,0,0,-1,-1,-1,0,-1,0,0,0],
  [1,-1,0,0,2,-1,-1,-1,0,-1,0,0,0],
  [0,-2,2,0,2,0,0,0,0,0,0,0,0],
  [1,1,0,0,0,-1,-1,-1,0,1,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,-2,0],
  [0,0,0,0,0,0,0,0,0,0,-2,-2,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,2]]

theorem invertible : [S,T,X,K,twiceInv].all (size · 13) = true ∧
    S ⋆ₘ S = unit ∧ T ⋆ₘ T = unit ∧ X ⋆ₘ X = unit ∧ (tr K) = K ∧
    K ⋆ₘ twiceInv = unit.map (List.map (2 * ·)) := by decide +kernel

theorem braids : S ⋆ₘ T ⋆ₘ S = T ⋆ₘ S ⋆ₘ T ∧ S ⋆ₘ X ⋆ₘ S = X ⋆ₘ S ⋆ₘ X := by
  decide +kernel

theorem octagon : X ⋆ₘ T ⋆ₘ X ⋆ₘ T = T ⋆ₘ X ⋆ₘ T ⋆ₘ X := by decide +kernel

theorem polarity : (tr S) ⋆ₘ K = K ⋆ₘ S ∧ (tr T) ⋆ₘ K = K ⋆ₘ T ∧
    (tr X) ⋆ₘ K = K ⋆ₘ S ⋆ₘ X ⋆ₘ S := by decide +kernel

def covers (op : Mat) (targets : List Block) (p : Nat) (q : Nat) (C : Mat) : Bool :=
  size C 4 && (det4 C).natAbs == 1 &&
    (op ⋆ₘ (tr positive[p-1]!) == (tr targets[q-1]!) ⋆ₘ C)

theorem actionS :
    covers S positive 1 1 [[-1,0,0,0],[0,0,-1,1],[0,0,-1,0],[0,1,-1,0]] = true ∧
    covers S positive 2 4 [[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]] = true ∧
    covers S positive 3 5 [[-1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]] = true ∧
    covers S positive 4 2 [[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]] = true ∧
    covers S positive 5 3 [[-1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]] = true ∧
    covers S positive 6 6 [[-1,0,0,0],[0,1,0,0],[1,0,0,1],[1,0,1,0]] = true ∧
    covers S positive 7 7 [[-1,0,0,0],[0,0,-1,1],[0,0,-1,0],[0,1,-1,0]] = true := by
  decide +kernel

theorem actionT :
    covers T positive 1 2 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] = true ∧
    covers T positive 2 1 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] = true ∧
    covers T positive 3 3 [[-1,0,0,0],[-1,0,1,0],[-1,1,0,0],[0,0,0,1]] = true ∧
    covers T positive 4 4 [[-1,0,0,0],[0,-1,0,0],[0,-1,0,1],[0,-1,1,0]] = true ∧
    covers T positive 5 6 [[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]] = true ∧
    covers T positive 6 5 [[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]] = true ∧
    covers T positive 7 7 [[0,0,0,1],[0,-1,0,0],[0,0,-1,0],[1,0,0,0]] = true := by
  decide +kernel

theorem actionX :
    covers X positive 1 1 [[0,0,-1,1],[0,-1,0,0],[-1,0,0,-1],[0,0,0,-1]] = true ∧
    covers X positive 2 2 [[-1,0,0,0],[0,1,0,0],[1,0,0,1],[1,0,1,0]] = true ∧
    covers X positive 3 3 [[0,0,0,-1],[0,-1,0,0],[0,0,-1,0],[-1,0,0,0]] = true ∧
    covers X positive 4 6 [[-1,0,0,0],[0,0,-1,0],[1,1,-1,0],[1,0,-1,1]] = true ∧
    covers X positive 5 7 [[0,1,0,-1],[0,-1,1,0],[-1,-1,1,0],[0,0,1,0]] = true ∧
    covers X positive 6 4 [[-1,0,0,0],[1,-1,1,0],[0,-1,0,0],[1,-1,0,1]] = true ∧
    covers X positive 7 5 [[0,1,-1,0],[0,-1,0,1],[0,0,0,1],[-1,-1,0,1]] = true := by
  decide +kernel

theorem actionK :
    covers K negative 1 1 [[-1,0,0,0],[0,-1,1,0],[0,1,0,0],[0,0,0,-1]] = true ∧
    covers K negative 2 2 [[0,0,0,-1],[0,1,-1,0],[0,-1,0,0],[-1,0,0,0]] = true ∧
    covers K negative 3 3 [[0,0,1,0],[1,0,-1,1],[0,1,0,-1],[0,-1,1,0]] = true ∧
    covers K negative 4 4 [[0,0,0,1],[-1,0,0,0],[1,1,0,0],[0,-1,1,0]] = true ∧
    covers K negative 5 5 [[0,0,-1,0],[-1,0,1,-1],[0,-1,0,1],[0,1,-1,0]] = true ∧
    covers K negative 6 6 [[0,-1,0,0],[0,0,-1,1],[-1,1,0,-1],[0,-1,1,0]] = true ∧
    covers K negative 7 7 [[1,0,0,0],[0,1,-1,0],[0,-1,0,0],[0,0,0,1]] = true := by
  decide +kernel

#print axioms invertible
#print axioms braids
#print axioms octagon
#print axioms polarity
#print axioms actionS
#print axioms actionT
#print axioms actionX
#print axioms actionK

end Graviterra.FourDirections
