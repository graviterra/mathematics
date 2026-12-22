import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTriGraph

/-!
# The changed bond parameters exhaust the entire hidden direction
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open Refocus
open scoped InnerProductSpace Real
open Real (sin cos)
namespace Triangle


theorem all_hidden (d : Plane) :
    d ∈ missed (force 3) {π} ↔ d 0 = 0 := by
  rw [(spec 3).missed_eq,isClosed_singleton.closure_eq]
  constructor
  · intro hd
    exact (dark_iff _).mp (quiet_dark (mem_singleton π) Real.pi_ne_zero hd)
  · intro hd
    have hb := (resonant (by norm_num) sine3).mem
    rw [split_coord d,hd,zero_smul,zero_add]
    exact Submodule.smul_mem _ _ hb

/-- For this fixed graph, no other competitors are needed to obtain every
possible force-difference value. The evaluation point can vary. -/
theorem fixed_pair : missed (force 3) {π} = Set.range (fun y => force 3 y - force 5 y) := by
  ext d
  rw [all_hidden]
  constructor
  · intro hd
    refine ⟨(d 1 / 16) • b,?_⟩
    simp only [vary]
    have ey : ((d 1 / 16) • b) 1 = d 1 / 16 := by simp [b]
    rw [ey,show ((5:ℝ)^2-9)*(d 1/16) = d 1 by ring]
    simpa only [hd,zero_smul,zero_add] using (split_coord d).symm
  · rintro ⟨y,rfl⟩
    simp only [vary]
    simp [b]

theorem cloud_test (x : Plane) {B : ℝ} (hb : 0 < B) (d : Plane) :
    (∃ c : ℝ, ∀ y ∈ cloud (force 3) {π} x B, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = c) ↔
      d 0 = 0 :=
  (binary_iff (spec 3) (mixed_analytic _ _ _) (subset_closure (mem_singleton π))
    Real.pi_ne_zero x hb).symm.trans (all_hidden d)

end Triangle

assert_kernel_only Triangle.all_hidden
assert_kernel_only Triangle.fixed_pair
assert_kernel_only Triangle.cloud_test

end TetraStereo.Engine.RingSaddle.Passage
end
