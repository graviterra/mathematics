import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessReturn

/-! # All spatial components refocus on the same return -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Multi
open scoped InnerProductSpace
variable {h : ℝ}

def Refocus (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (w : ι → ℝ) (h : ℝ) : Prop :=
  Complete (linearBonds (B.edge Y) w) ∧
    ∀ q v, Motion (linearBonds (B.edge Y) w) q v →
      (∑ a, B.translation a • v 0 a) = 0 → q h = q 0 ∧ v h = v 0

omit [DecidableEq ι] in
theorem refocus (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] (r : LinearReturn B.vec w B.translation h) : B.Refocus Y w h := by
  refine ⟨complete_linear _,?_⟩
  intro q v m hz
  have eq (y : Y) : proj Y y (q h) = proj Y y (q 0) ∧ proj Y y (v h) = proj Y y (v 0) := by
    let L := (proj Y (Ω := Ω) y).toContinuousLinearMap
    have p : Motion (springOp B.vec w) (fun t => L (q t)) (fun t => L (v t)) := by
      refine ⟨fun t => L.hasFDerivAt.comp_hasDerivAt t (m.position t),fun t => ?_⟩
      have e : springOp B.vec w (L (q t)) = L (linearBonds (B.edge Y) w (q t)) :=
        (B.spatial y _ _).symm
      rw [e]
      exact L.hasFDerivAt.comp_hasDerivAt t (m.velocity t)
    apply r.2 _ _ p
    change ∑ a, B.translation a * ⟪y,v 0 a⟫_ℝ = 0
    simpa [inner_sum,real_inner_smul_right] using congrArg (fun x => ⟪y,x⟫_ℝ) hz
  constructor
  · ext a
    exact ext_inner_left ℝ fun y => congrArg (fun x : Pos Ω ℝ => x a) (eq y).1
  ext a
  exact ext_inner_left ℝ fun y => congrArg (fun x : Pos Ω ℝ => x a) (eq y).2

theorem prescribed [Nonempty Ω] (s : B.Joined Finset.univ) (hh : 0 < h) :
    ∃ w, (∀ i, 0 < w i) ∧ PairRank (profiles (degree Ω) B.vec w) ∧
      Nonempty (Multi.Modal.Resonance B.vec w h) ∧
      ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y],
        B.Refocus Y w h := by
  obtain ⟨u,hp,hr,hs,z⟩ := B.return_time s hh
  exact ⟨u,hp,hr,hs,fun Y _ _ _ => B.refocus Y z⟩

assert_kernel_only Refocus
assert_kernel_only refocus
assert_kernel_only prescribed
end TetraStereo.Engine.RingSaddle.Passage.Network
end
