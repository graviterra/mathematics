import TetraStereo.Combinatorics.UniversalRecoverTraffic
import TetraStereo.Combinatorics.UniversalRecoverDynamics

/-! # Distinguishing the information in returns, traffic and the ring itself -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic

open Finset Function Defect
variable {n : ℕ} [NeZero n]

/-- Pooling over both starting point and displacement removes every
invertible affine reindexing, including ones that change adjacency. -/
theorem traffic_affine (w : ZMod n → Bool) (u c : ZMod n)
    (onto : Surjective (fun i => u*i+c)) :
    traffic (fun i => w (u*i+c)) = traffic w := by
  have onto' : Surjective (fun i => u*i) := by
    intro i
    obtain ⟨j,hj⟩ := onto (i+c)
    exact ⟨j,add_right_cancel hj⟩
  let e := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp onto)
  let d := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp onto')
  apply traffic_iff.mpr
  funext s
  unfold spread
  refine Fintype.sum_equiv d _ _ (fun a => ?_)
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  have eq : u*(i+s*a)+c = e i+s*d a := by
    change u*(i+s*a)+c = u*i+c+s*(u*a)
    ring
  dsimp only
  rw [eq]
  rfl

def adjacentFive (i : ZMod 5) := decide (i = 0 ∨ i = 1)
def spacedFive (i : ZMod 5) := decide (i = 0 ∨ i = 2)
def singleFive (i : ZMod 5) := decide (i = 0)

theorem different_rings :
    ∀ c : ZMod 5, (∃ i, adjacentFive i ≠ spacedFive (i+c)) ∧
      (∃ i, adjacentFive i ≠ spacedFive (c-i)) := by decide

theorem lost_adjacency :
    Defect.mismatch adjacentFive 1 = 2 ∧ Defect.mismatch spacedFive 1 = 4 := by decide

theorem same_traffic : traffic adjacentFive = traffic spacedFive := by
  have onto : Surjective (fun i : ZMod 5 => 3*i+0) := by
    intro i
    exact ⟨2*i,by dsimp only; rw [← mul_assoc,show (3:ZMod 5)*2 = 1 by decide,one_mul,add_zero]⟩
  have eq : (fun i => adjacentFive (3*i+0)) = spacedFive := by
    funext i
    exact (show ∀ j : ZMod 5, adjacentFive (3*j+0) = spacedFive j by decide) i
  rw [← eq,traffic_affine adjacentFive 3 0 onto]

theorem five_echo (w : ZMod 5 → Bool) (mix : Mixed w) (t : ℕ) :
    Echo w t ↔ 5 ∣ t := by
  rw [echo_iff]
  have h : Periodic w ((5 : ℕ) : ZMod 5) := by intro i; rw [ZMod.natCast_self,add_zero]
  exact prime_period h mix (by decide)

/-- The same exact set of return times leaves different pooled counts. -/
theorem same_returns_different_counts :
    (∀ t, (Echo adjacentFive t ↔ 5 ∣ t) ∧ (Echo singleFive t ↔ 5 ∣ t)) ∧
      traffic adjacentFive 1 = 12 ∧ traffic singleFive 1 = 8 := by
  refine ⟨fun t => ⟨five_echo _ ⟨0,2,by decide⟩ t,five_echo _ ⟨0,1,by decide⟩ t⟩,?_⟩
  decide

assert_kernel_only traffic_affine
assert_kernel_only different_rings
assert_kernel_only lost_adjacency
assert_kernel_only same_traffic
assert_kernel_only five_echo
assert_kernel_only same_returns_different_counts
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
