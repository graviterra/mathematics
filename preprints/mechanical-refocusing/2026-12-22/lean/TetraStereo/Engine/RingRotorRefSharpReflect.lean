import TetraStereo.Engine.RingRotorRefSharpModel

/-!
# Reflection acts on the entire family of mixture flows
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Filter Asymptotics
open scoped Topology
open Real Refocus MassCycle MassCycle.Square
open scoped InnerProductSpace

namespace Sharp

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {x y p : Positions 4 Y} {i : ZMod 4} {u : ℝ}
    {r : ℕ}
open Half

def mirror (q : RingData) (i : ZMod 4) := q (-i)

theorem mirror_mirror (q : RingData) : mirror (mirror q) = q := by
  funext i; simp [mirror]

def load (q : RingData) (x : Positions 4 Y) (i : ZMod 4) :=
  ∑ u ∈ nodes q i,
    ((-stiff (q i) i u) • (x i - x (i+1)) +
      (amount (q i) u * radius u ^ 3 /
         Real.sqrt (‖x i - x (i+1)‖^2 + radius u^2)) • (x i - x (i+1)))

theorem apply_force (q : RingData) (x : Positions 4 Y) (i : ZMod 4) :
    force q x i = load q x i - load q x (i-1) := by
  have h : force q x = ∑ j, (Exchange.J Y j).adjoint (load q x j) := by
    simp only [force,Multi.field,mixed,ContinuousLinearMap.zero_apply,zero_add,
      Finset.sum_apply,Finset.sum_sigma,load,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro u _
    rw [Bond.force,Bond.linear,amplitude]
    simp only [Bond.r,atom,Exchange.J,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,edge_apply,scale,Real.sqrt_one,inv_one,
      one_smul,map_add,map_smul]
  rw [h, Exchange.J,vertex_force]
  simp only [scale,Real.sqrt_one,inv_one,one_smul]

theorem mean_zero (q : RingData) (x : Positions 4 Y) :
    mean Y (force q x) = 0 := by
  have hi : (0:ZMod 4)-1 = 3 ∧ (1:ZMod 4)-1 = 0 ∧ (2:ZMod 4)-1 = 1 ∧
      (3:ZMod 4)-1 = 2 := by decide
  have hz : force q x 0 + force q x 1 + force q x 2 + force q x 3 = 0 := by
    simp only [apply_force,hi]
    abel
  apply PiLp.ext
  intro i
  rw [mean_apply,hz,smul_zero]
  rfl

omit [FiniteDimensional ℝ Y] in
theorem load_reflected (q : RingData) (x p : Positions 4 Y) (i : ZMod 4) :
    load (mirror q) (flip Y x + π • mean Y p) i = -load q x (-i) := by
  have eq : (flip Y x + π • mean Y p) i - (flip Y x + π • mean Y p) (i+1) =
      -(x (-i) - x (-i+1)) := by
    simp only [PiLp.add_apply,PiLp.smul_apply,flip_apply,mean_apply,
      show 1 - (i+1) = -i by abel,show 1-i = -i+1 by abel]
    abel
  rw [load,load,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro u _
  simp only [eq,mirror,stiff,Exchange.w_neg,smul_neg,norm_neg]
  abel

theorem reflected (q : RingData) (x p : Positions 4 Y) :
    force (mirror q) (flip Y x + π • mean Y p) = flip Y (force q x) := by
  apply PiLp.ext
  intro i
  rw [flip_apply,apply_force,apply_force,load_reflected,load_reflected,
    show -(i-1) = 1-i by abel,show 1-i-1 = -i by abel]
  abel

theorem step_motion {p : RingData} {q v : ℝ → Positions 4 Y} (hq : Motion (force p) q v) :
    Motion (force (mirror p)) (fun t => Half.flip Y (q t) + π • mean Y (v t))
      (fun t => Half.flip Y (v t)) := by
  constructor
  · intro t
    have hx := (Half.flip Y).hasFDerivAt.comp_hasDerivAt t (hq.position t)
    have hy := ((π • mean Y).hasFDerivAt.comp_hasDerivAt t (hq.velocity t))
    rw [ContinuousLinearMap.smul_apply,mean_zero,smul_zero] at hy
    simpa only [add_zero,Function.comp_def,ContinuousLinearMap.smul_apply] using hx.add hy
  · intro t
    rw [reflected]
    exact (Half.flip Y).hasFDerivAt.comp_hasDerivAt t (hq.velocity t)

theorem conjugate (q : RingData) (t : ℝ) (z : Positions 4 Y × Positions 4 Y) :
    (spec (mirror q)).atTime t (step Y z) = step Y ((spec q).atTime t z) := by
  have m := step_motion ((spec q).run z)
  have hs := (spec (mirror q)).actual (regular _) m t
  rw [(spec q).start] at hs
  exact hs

theorem half_linear (q : RingData) :
    (fun z => (spec q).atTime π z - step Y z) =O[𝓝 0] fun z => ‖z‖^3 := by
  have hz : field (Y := Y) pythagorean 0 = 0 := by rw [← Exchange.near_field,map_zero]
  have b := third_order (Y := Y) q
  rw [Exchange.near_field] at b
  have e := (spec q).atTime_sub_isBigO (complete pythagorean) (regular q)
    (Square.regular _) (stationary q) hz b pi_pos.le
  rwa [phase] at e

theorem double_phase (q : RingData) :
    (spec (Y := Y) q).atTime (2*π) = (spec q).atTime π ∘ (spec q).atTime π := by
  funext z
  rw [two_mul,Complete.at_add _ (regular q)]
  rfl

assert_kernel_only mirror_mirror
assert_kernel_only apply_force
assert_kernel_only mean_zero
assert_kernel_only load_reflected
assert_kernel_only reflected
assert_kernel_only step_motion
assert_kernel_only conjugate
assert_kernel_only half_linear
assert_kernel_only double_phase
end Sharp
end TetraStereo.Engine.RingSaddle.Passage
end
