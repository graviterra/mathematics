import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSquare
import TetraStereo.Engine.RingRotorRefSeventh

/-!
# Four active springs with identical near frequencies and cubic response
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

namespace MassCycle.Square.Exchange
open Real Refocus
open scoped InnerProductSpace
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {x y p : Positions 4 Y} {i c : ZMod 4}


/-- All four edges have positive rest parameters. The distinguished
edge has twice the smoothing radius. Indices 1 and -1 will be exchanged. -/
def a (c i : ZMod 4) : ℝ := if i = c then 2 else 1

theorem a_pos (c i : ZMod 4) : 0 < a c i := by unfold a;split <;> norm_num

def w (i : ZMod 4) := (bonds pythagorean i).k

def k (c i : ZMod 4) := w i + a c i^2

theorem k_pos (c i : ZMod 4) : 0 < k c i :=
  add_pos_of_pos_of_nonneg (bonds pythagorean i).hk (sq_nonneg _)

def laws (c i : ZMod 4) : Stretch where
  a := a c i
  k := k c i
  rest := a c i^3/k c i
  hk := k_pos c i
  ha := a_pos c i
  hr := (div_pos (pow_pos (a_pos c i) _) (k_pos _ _)).le

theorem active (c i : ZMod 4) : 0 < (laws c i).rest :=
  div_pos (pow_pos (a_pos c i) _) (k_pos _ _)

theorem shorter (c i : ZMod 4) : (laws c i).rest < (laws c i).a := by
  change a c i^3/k c i < a c i
  have ha := a_pos c i
  have hw : 0 < w i := (bonds pythagorean i).hk
  rw [div_lt_iff₀ (k_pos c i),k]
  nlinarith [mul_pos ha hw]

theorem w_neg (i : ZMod 4) : w (-i) = w i := by
  have h : (-i = 0 ↔ i = 0) ∧ (-i = 2 ↔ i = 2) := by
    exact (show ∀ i : ZMod 4, (-i = 0 ↔ i = 0) ∧ (-i = 2 ↔ i = 2) by decide) i
  simp only [w,bonds,h.1,h.2]

theorem laws_neg (c i : ZMod 4) : laws (-c) (-i) = laws c i := by
  simp [laws,k,w_neg,a]

abbrev J (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :=
  edge Y (scale (fun _ : ZMod 4 => 1))

theorem tested (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] : PairTests (J Y) := by
  have hs : SitePair.Simple (id : ZMod 4 → ZMod 4) (fun i => i+1) := by
    unfold SitePair.Simple; decide
  exact SitePair.tests Y hs (c := scale (fun _ => 1)) (by simp [scale])

def spring (c : ZMod 4) : ZMod 4 → Bond (Positions 4 Y) Y :=
  Stretch.bond (J Y) (laws c)

def force (c : ZMod 4) : Positions 4 Y → Positions 4 Y :=
  Stretch.force (J Y) (laws c)

theorem representation (c : ZMod 4) :
    force (Y := Y) c = mixed Finset.univ (spring c) 0 := by
  have ha : Stretch.active (laws c) = Finset.univ := by
    ext i
    simp [Stretch.active,active]
  have hz : linearBonds (J Y) (Stretch.passive (laws c)) = 0 := by
    simp [linearBonds,Stretch.passive,active]
  rw [force,Stretch.assembly,ha,hz,spring]

theorem spec (c : ZMod 4) : Complete (force (Y := Y) c) :=
  (Stretch.split _ _).complete

theorem analytic (c : ZMod 4) : AnalyticOnNhd ℝ (force (Y := Y) c) univ :=
  Stretch.smooth _ _

theorem regular (c : ZMod 4) : ContDiff ℝ 1 (force (Y := Y) c) :=
  (analytic c).contDiff

end MassCycle.Square.Exchange

assert_kernel_only MassCycle.Square.Exchange.a_pos
assert_kernel_only MassCycle.Square.Exchange.k_pos
assert_kernel_only MassCycle.Square.Exchange.active
assert_kernel_only MassCycle.Square.Exchange.shorter
assert_kernel_only MassCycle.Square.Exchange.w_neg
assert_kernel_only MassCycle.Square.Exchange.laws_neg
assert_kernel_only MassCycle.Square.Exchange.tested
assert_kernel_only MassCycle.Square.Exchange.representation
assert_kernel_only MassCycle.Square.Exchange.spec
assert_kernel_only MassCycle.Square.Exchange.analytic
assert_kernel_only MassCycle.Square.Exchange.regular

end TetraStereo.Engine.RingSaddle.Passage
end
