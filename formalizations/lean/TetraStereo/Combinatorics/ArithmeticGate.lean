import Mathlib.Data.Fintype.Prod
import TetraStereo.KernelOnly

/-!
# Unique gate extensions with a fixed palette (Family 018)

The three colors are numbered 0, 1, 2. A domain restriction is an edge
to the omitted color. These local checks do not assume a circuit reduction.
-/

namespace ArithmeticReconstruction.Gate

abbrev Color := Fin 3

def valid (x y : Bool) (g k h t s z : Color) : Bool :=
  let a : Color := if x then 1 else 0
  let b : Color := if y then 1 else 0
  g != 1 && k != 0 && h != 1 && s != 0 && z != 2 &&
  b != g && g != k && k != b &&
  h != a && h != b && t != a && t != g && t != h &&
  h != z && z != s && s != h

def expected (x y : Bool) : Color × Color × Color × Color × Color :=
  match x, y with
  | false, false => (2,1,2,1,1)
  | false, true  => (0,2,2,1,1)
  | true, false  => (2,1,2,0,1)
  | true, true   => (0,2,0,2,2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unique_and : ∀ (x y : Bool) (g k h t s z : Color),
    valid x y g k h t s z = true ↔
    (g,k,h,t,s) = expected x y ∧ z = (if x && y then 1 else 0) := by
  decide +kernel

assert_kernel_only unique_and

end ArithmeticReconstruction.Gate
