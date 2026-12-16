import TetraStereo.Combinatorics.UniversalOrbitRingGraphCounts
import TetraStereo.Combinatorics.UniversalOrbitRingSpatial

/-! # All three tests use live, correctly bonded addresses of the chain -/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip Twist
noncomputable section
variable {n : ℕ}

theorem labels : ∀ i : Fin 3, let s := site i
    s.a < 30 ∧ s.b < 30 ∧ s.l₀ < 30 ∧ s.l₁ < 30 ∧ s.r₀ < 30 ∧ s.r₁ < 30 := by
  decide +kernel

private def live (k : Fin n) {i : ℕ} (h : i < 30) : Address n :=
  (k,⟨i,lt_trans h (by decide)⟩)

private theorem live_present (k : Fin n) {i : ℕ} (h : i < 30) : Present (live k h) :=
  present_safe h

def probe (k : Fin n) (i : Fin 3) : Site (Address n) :=
  let h := labels i
  ⟨live k h.1,live k h.2.1,live k h.2.2.1,live k h.2.2.2.1,
    live k h.2.2.2.2.1,live k h.2.2.2.2.2⟩

theorem probe_present (k : Fin n) (i : Fin 3) : let s := probe k i
    Present s.a ∧ Present s.b ∧ Present s.l₀ ∧ Present s.l₁ ∧ Present s.r₀ ∧ Present s.r₁ := by
  simp [probe,live_present]

private theorem live_bond (k : Fin n) {i j : ℕ} (hi : i < 30) (hj : j < 30) :
    bond (live k hi) (live k hj) = Triple.order i j :=
  same_bond (live_present k hi) (live_present k hj)

theorem probe_topology (k : Fin n) (i : Fin 3) : let s := probe k i
    bond s.a s.b = 2 ∧ bond s.a s.l₀ = 1 ∧ bond s.a s.l₁ = 1 ∧
    bond s.b s.r₀ = 1 ∧ bond s.b s.r₁ = 1 := by
  simp only [probe,live_bond]
  exact Triple.topology i

/-- The direction and margins can be chosen separately at each block.
All six coordinates of the test are looked up on the single embedded graph. -/
theorem probe_iff (k : Fin n) (strict : Bool) (i : Fin 3) (m : V) (z : Fin 6 → ℝ) :
    let s := probe k i
    Pose.Relax.Accepts (point s.b - point s.a) (s.normals .E point) m
      (z (i.castAdd 3)) (z (i.natAdd 3)) strict ↔ Triple.check strict i m z := by
  have eq : (probe k i).normals .E point =
      (site i).normals .E (positions (coord k)) := by
    funext j
    fin_cases j <;> rfl
  dsimp only
  rw [eq]
  exact reads_iff k strict i m z

assert_kernel_only labels
assert_kernel_only probe_present
assert_kernel_only probe_topology
assert_kernel_only probe_iff
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
