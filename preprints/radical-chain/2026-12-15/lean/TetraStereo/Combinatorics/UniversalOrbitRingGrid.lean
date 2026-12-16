import TetraStereo.Combinatorics.UniversalOrbitRing

/-! # Exact grid certificates for the periodic junction

All lengths are in units of 0.0001 Å. The limits give bounds on actual
length, checked by squaring integers. A zero upper limit denotes no cap.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain

def squareLen (v : Grid) : ℤ := (v 0)^2 + (v 1)^2 + (v 2)^2

/-- Bonded ranges, followed by nonbonded lower bounds for C/C, H/H and C/H.
Geminal hydrogen pairs (attached to the very same carbon) have their own bound. -/
def limits (i j o : ℕ) (same : Bool) : ℕ × ℕ :=
  if o = 2 then (13300,13400)
  else if o = 1 then
    if i < 24 ∧ j < 24 then (15000,15600) else (10800,11000)
  else if i < 24 ∧ j < 24 then (24500,0)
  else if 24 ≤ i ∧ 24 ≤ j then
    if same ∧ host i = host j then (17300,0) else (22400,0)
  else (20600,0)

abbrev Within (r : ℕ × ℕ) (d : ℤ) :=
  (r.1 : ℤ)^2 ≤ d ∧ (r.2 ≠ 0 → d ≤ (r.2 : ℤ)^2)

def link (i j : ℕ) : ℕ := if i = 2 ∧ j = 15 then 1 else 0

set_option maxHeartbeats 10000000 in
theorem intra : ∀ i j : Fin 66, i ≠ j →
    Within (limits i j (Triple.order i j) true) (squareLen (grid j - grid i)) := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem inter : ∀ i j : Fin 66, i.val ≠ 30 → j.val ≠ 41 →
    Within (limits i j (link i j) false) (squareLen (grid j + step - grid i)) := by
  decide +kernel

theorem slab : ∀ i : Fin 66, -50000 ≤ grid i 2 ∧ grid i 2 ≤ 50000 := by
  decide +kernel

assert_kernel_only intra
assert_kernel_only inter
assert_kernel_only slab
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
