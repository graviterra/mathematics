import TetraStereo.Combinatorics.UniversalConicTripleSites

/-! # Indexed triene with an exact threefold rotation

The 24 carbons form a cycle, with three double bonds eight steps apart.
Atoms 24 through 65 are hydrogens. Rotation cycles all three ordered
sites, including their carrier orders. The checks use integer atom
indices and exact rational positions. They do not impose a force field.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple
open Twist
noncomputable section

def host (i : ℕ) :=
  if i < 30 then 8*((i-24)/2) + (i-24)%2
  else 8*(((i-30)%18)/6) + 2 + (i-30)%6

def directed (i j : ℕ) :=
  if i < 24 then
    if j = (i+1)%24 then if i%8 = 0 then 2 else 1
    else if 24 ≤ j ∧ j < 66 ∧ host j = i then 1 else 0
  else 0

def order (i j : ℕ) := directed i j + directed j i

def turn (i : ℕ) :=
  if i < 24 then (i+8)%24
  else if i < 30 then 24+(i-24+2)%6
  else 30 + 18*((i-30)/18) + (i-30+6)%18

def rotate (p : Q) : Q := ![p 2,p 0,p 1]

theorem cycle : ∀ i : Fin 24, order i ((i.val+1)%24) =
    if i.val%8 = 0 then 2 else 1 := by decide +kernel

theorem hydrogen : ∀ i : Fin 42, host (24+i.val) < 24 ∧
    order (24+i.val) (host (24+i.val)) = 1 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem valence : ∀ i : Fin 66,
    ((List.range 66).map (order i)).sum = if i.val < 24 then 4 else 1 := by
  decide +kernel

theorem topology : ∀ i, let s := site i
    order s.a s.b = 2 ∧ order s.a s.l₀ = 1 ∧ order s.a s.l₁ = 1 ∧
      order s.b s.r₀ = 1 ∧ order s.b s.r₁ = 1 := by decide +kernel

theorem rotation : ∀ i : Fin 66, turn i < 66 ∧ turn (turn (turn i)) = i ∧
    coordinates (turn i) = rotate (coordinates i) := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem preserves_graph : ∀ i j : Fin 66, order (turn i) (turn j) = order i j := by
  decide +kernel

theorem orbit : ∀ i : Fin 3, let s := site i
    site (i+1) = ⟨turn s.a,turn s.b,turn s.l₀,turn s.l₁,turn s.r₀,turn s.r₁⟩ := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem distinct : Function.Injective (fun i : Fin 66 => coordinates i) := by
  have n : (List.ofFn (fun i : Fin 66 => coordinates i 0)).Nodup := by decide +kernel
  exact fun _ _ e => (List.nodup_ofFn.mp n) (congrFun e 0)

assert_kernel_only cycle
assert_kernel_only hydrogen
assert_kernel_only valence
assert_kernel_only topology
assert_kernel_only rotation
assert_kernel_only preserves_graph
assert_kernel_only orbit
assert_kernel_only distinct
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple
