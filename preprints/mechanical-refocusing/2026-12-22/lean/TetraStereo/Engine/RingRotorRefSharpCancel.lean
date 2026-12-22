import TetraStereo.Engine.RingRotorRefSharpReflect
import TetraStereo.Engine.RingRotorRefSharpTransfer
import TetraStereo.Engine.RingRotorRefMultiBound

/-!
# Antisymmetric first differing moment on the four-cycle

Equality of the first n moments makes the force difference start at
degree 2n+3. If the next moment differences at reflected pairs cancel,
the full phase jets agree through degree 2n+4.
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

variable {p q : RingData} {n : ℕ}

def Agree (n : ℕ) (p q : RingData) :=
  ∀ i, ∀ j < n, (p i).mom j = (q i).mom j

def Balanced (n : ℕ) (p q : RingData) :=
  ∀ i, (p i).mom n + (p (-i)).mom n = (q i).mom n + (q (-i)).mom n

theorem Agree.mirror {n : ℕ} (a : Agree n p q) :
    Agree n (Sharp.mirror p) (Sharp.mirror q) := fun i => a (-i)

theorem contact (a : Agree n p q) :
    (fun x => force (Y := Y) p x - force q x) =O[𝓝 0] fun x => ‖x‖^(2*n+3) := by
  apply Multi.isBigO (valid p) (valid q) ((near_eq p).trans (near_eq q).symm) n
  intro i j hj
  rw [moment,moment,a i j hj]

theorem cancellation (a : Agree n p q) (b : Balanced n p q) :
    (fun x => (force (Y := Y) p x - force q x) + (force (mirror p) x - force (mirror q) x))
      =O[𝓝 0] fun x => ‖x‖^(2*n+5) := by
  rw [show 2*n+5 = 2*(n+1)+3 by omega]
  apply Multi.isBigO_add (valid p) (valid q) (valid (mirror p)) (valid (mirror q))
    ((near_eq p).trans (near_eq q).symm) ((near_eq _).trans (near_eq _).symm) (n+1)
  intro i j hj
  simp only [moment,mirror]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
  · rw [a i j h,a (-i) j h]
  · exact b i

theorem half_cancel (a : Agree n p q) (b : Balanced n p q) :
    (fun z => (spec p).atTime π (step Y z) - (spec q).atTime π (step Y z) +
      step Y ((spec p).atTime π z - (spec q).atTime π z))
      =O[𝓝 0] fun z => ‖z‖^(2*n+5) := by
  have e := paired_flow (n := 2*n+2) (spec (Y := Y) p) (spec q)
    (spec (mirror p)) (spec (mirror q)) (analytic _) (analytic _) (analytic _) (analytic _)
    (stationary _) (stationary _) (stationary _) (stationary _)
    (third_order _) (third_order _) (third_order _) (third_order _)
    (contact a) (contact a.mirror) (cancellation a b) pi_pos.le
  refine IsBigO.trans (IsBigO.of_bound ‖step Y‖ ?_) e
  filter_upwards with z
  have ep := conjugate (mirror p) π z
  have eq := conjugate (mirror q) π z
  rw [mirror_mirror] at ep eq
  rw [ep,eq,← map_sub,← map_add,add_comm]
  exact (step Y).le_opNorm _

theorem phase_bound (a : Agree n p q) (b : Balanced n p q) :
    (fun z => (spec (Y := Y) p).atTime (2*π) z - (spec q).atTime (2*π) z)
      =O[𝓝 0] fun z => ‖z‖^(2*n+5) := by
  have ap := (spec (Y := Y) p).analytic_atTime (analytic p) π
  have aq := (spec (Y := Y) q).analytic_atTime (analytic q) π
  have d := (spec (Y := Y) p).atTime_sub_isBigO (spec q) (regular p) (regular q)
    (stationary p) (stationary q) (contact a) pi_pos.le
  have e := half_cancel (Y := Y) a b
  rw [show 2*n+5 = 2+(2*n+2)+1 by omega] at e
  have u := square_approx (m := 2) (k := 2*n+2)
    (ap 0 (mem_univ _)) (aq 0 (mem_univ _)) e (half_linear p) (half_linear q) d
  rw [double_phase,double_phase,show 2*n+5 = 2+(2*n+2)+1 by omega]
  exact u

/-- An antisymmetric difference delays the first possible separation
by another two orders. The two full phase maps are compared at the same input. -/
theorem phase_agreement (a : Agree n p q) (b : Balanced n p q)
    (i : ℕ) (hi : i ≤ 2*n+4) :
    iteratedFDeriv ℝ i ((spec (Y := Y) p).atTime (2*π)) 0 =
      iteratedFDeriv ℝ i ((spec q).atTime (2*π)) 0 := by
  exact analytic_jet_eq_of_isBigO ((spec p).analytic_atTime (analytic p) _)
    ((spec q).analytic_atTime (analytic q) _) (phase_bound a b) i (by omega)

assert_kernel_only phase_bound
assert_kernel_only contact
assert_kernel_only cancellation
assert_kernel_only half_cancel
assert_kernel_only phase_agreement
end Sharp
end TetraStereo.Engine.RingSaddle.Passage
end
