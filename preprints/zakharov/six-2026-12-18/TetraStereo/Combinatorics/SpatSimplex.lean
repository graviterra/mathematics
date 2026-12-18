import TetraStereo.Combinatorics.SpatTree

/-! The projection with exactly one interior point. -/
namespace Zakharov.Slice.Spatial.Simplex
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

def corners (a f d : ℤ) : List Site3 := [(0,0,a),(3,0,f),(0,3,d)]

def allowed (a f d x y z : ℤ) :=
  let u := 3-x-y
  let h := max u (max x y)
  let val := (h-u)*a+(h-x)*f+(h-y)*d+3*z
  decide (x+y ≤ 3 ∧ 0 ≤ val ∧ val ≤ 3*h)

def pool (a f d : ℤ) : List Site3 :=
  ((List.range 4).flatMap fun (x : ℕ) => (List.range 4).flatMap fun (y : ℕ) =>
    (List.range 14).map fun (z : ℕ) => ((x:ℤ),(y:ℤ),(z:ℤ)-6)).filter
      fun p => allowed a f d p.1 p.2.1 p.2.2

def Cased (a f d : ℤ) :=
  ∃ t : ProofTree, t.check [(1,1,0)] (pool a f d) (corners a f d) = true

def range (a f d : ℤ) :=
  a ≤ f ∧ f ≤ a+2 ∧ a ≤ d ∧ d ≤ a+2 ∧ 0 ≤ a+f+d ∧ a+f+d ≤ 3

def Frame (b : Fin 3 → Row (Fin m)) (i j l : Fin m) :=
  b 0 i = 0 ∧ b 1 i = 0 ∧ b 0 j = 3 ∧ b 1 j = 0 ∧ b 0 l = 0 ∧ b 1 l = 3 ∧
    ∀ r, 0 ≤ b 0 r ∧ 0 ≤ b 1 r ∧ b 0 r + b 1 r ≤ 3

end Zakharov.Slice.Spatial.Simplex
