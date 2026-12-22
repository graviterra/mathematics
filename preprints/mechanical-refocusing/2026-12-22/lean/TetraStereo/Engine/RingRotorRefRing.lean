import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefAssembly
import TetraStereo.Engine.RingRotorRefCycle
import TetraStereo.Engine.RingRotorRefParameters

/-!
# One positive-rest bond identifies every centered edge law on any simple ring of length at least four
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open Refocus
open scoped InnerProductSpace
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] {n : ℕ} [NeZero n] {L M : Set ℝ} {h : ℝ}
  {m : ZMod n → ℝ} {a : ZMod n} {p q : ZMod n → Stretch}

namespace MassCycle

variable {g : ZMod n → Y → Y} {V : Positions n Y → ℝ}

/-- Equality of full endpoint/budget supports. The competitor may
use another schedule and any edge laws, provided the assembled
force has a differentiable potential. -/
theorem law (hn : 4 ≤ n) (hm : ∀ i, 0 < m i) (ha : 0 < (p a).rest)
    (hl : h ∈ closure L) (ht : h ≠ 0)
    (hv : Work (assembled (edge Y (scale m)) g) V)
    (he : observation (Stretch.force (edge Y (scale m)) p) L =
      observation (assembled (edge Y (scale m)) g) M) (i : ZMod n) (z : Y) :
    g i z - g i 0 = (p i).pull z := by
  let J := edge Y (scale m)
  have eq := (of_mass Y hn hm a).centered (Stretch.split J p) (fun i => (p i).hk.ne')
    (fun v hv => ((Stretch.test_iff J p v).mp hv) a ha) hv hl ht he i z
  rw [Stretch.pull_zero] at eq
  rw [sub_eq_sub_iff_sub_eq_sub] at eq
  rw [sub_zero] at eq
  exact eq.symm

/-- Positive rest parameters identify their own radii too. A radius
on a zero-rest spring never appears in the force. -/
theorem parameters [Nontrivial Y] (hn : 4 ≤ n) (hm : ∀ i, 0 < m i)
    (ha : 0 < (p a).rest) (hl : h ∈ closure L) (ht : h ≠ 0)
    (he : observation (Stretch.force (edge Y (scale m)) p) L =
      observation (Stretch.force (edge Y (scale m)) q) M) :
    ∀ i, Stretch.Same (p i) (q i) := by
  let J := edge Y (scale m)
  intro i
  rw [← Stretch.same_iff (Y := Y)]
  funext z
  have e := law hn hm ha hl ht (Stretch.split J q).work he i z
  simpa [Stretch.pull_zero] using e.symm

end MassCycle

assert_kernel_only MassCycle.law
assert_kernel_only MassCycle.parameters

end TetraStereo.Engine.RingSaddle.Passage
end
