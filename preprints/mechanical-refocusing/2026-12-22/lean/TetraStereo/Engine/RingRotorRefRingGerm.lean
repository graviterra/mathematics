import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRing
import TetraStereo.Engine.RingRotorRefPatchLaw

/-!
# All force-relevant ring parameters from a single germ of endpoint and budget records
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

variable {x v : Positions n Y} {D : Set (Positions n Y)} {B : ℝ}

theorem law_of_quiet (hn : 4 ≤ n) (hm : ∀ i, 0 < m i) (ha : 0 < (p a).rest)
    (ht : h ≠ 0)
    (he : ∀ y, Stretch.force (edge Y (scale m)) p y - assembled (edge Y (scale m)) g y ∈
      quiet (Stretch.stiffness (edge Y (scale m)) p) (Stretch.test (edge Y (scale m)) p) {h})
    (i : ZMod n) (z : Y) :
    g i z - g i 0 = (p i).pull z := by
  let J := edge Y (scale m)
  have eq := (of_mass Y hn hm a).rigid (f₁ := fun j => (p j).pull) he
    (fun y hy => (Stretch.test_iff J p y).mp (quiet_dark (mem_singleton h) ht hy) a ha)
    quiet_invariant (fun j => (p j).hk.ne') i z
  rw [Stretch.pull_zero,sub_eq_sub_iff_sub_eq_sub,sub_zero] at eq
  exact eq.symm

/-- An admitted patch of two-way trips with arbitrary interior
endpoints. For analytic alternative forces the conclusion is global. -/
theorem patch (hn : 4 ≤ n) (hm : ∀ i, 0 < m i) (ha : 0 < (p a).rest)
    (hl : h ∈ closure L) (hh : 0 < h)
    (hv : Work (assembled (edge Y (scale m)) g) V)
    (hg : AnalyticOnNhd ℝ (assembled (edge Y (scale m)) g) univ)
    (hx : D ∈ 𝓝 x) (hy : D ∈ 𝓝 ((Stretch.split (edge Y (scale m)) p).complete.atTime h (x,v)).1)
    (hp : Passage.kinetic v < B)
    (hq : Passage.kinetic ((Stretch.split (edge Y (scale m)) p).complete.atTime h (x,v)).2 < B)
    (he : LocalView (Stretch.force (edge Y (scale m)) p)
      (assembled (edge Y (scale m)) g) L M D B)
    (i : ZMod n) (z : Y) : g i z - g i 0 = (p i).pull z := by
  let J := edge Y (scale m)
  have ne := (Stretch.split J p).hidden_of_admitted (Stretch.smooth J p) hv hl hh hx hy hp hq he
  exact law_of_quiet hn hm ha hh.ne' (hidden_of_near (Stretch.smooth J p) hg ne) i z

theorem germ_law (hn : 4 ≤ n) (hm : ∀ i, 0 < m i) (ha : 0 < (p a).rest)
    (hl : h ∈ closure L) (hh : 0 < h)
    (hv : Work (assembled (edge Y (scale m)) g) V)
    (hg : AnalyticOnNhd ℝ (assembled (edge Y (scale m)) g) univ)
    (hx : Stretch.force (edge Y (scale m)) p x = 0)
    (he : SameGerm (Stretch.force (edge Y (scale m)) p)
      (assembled (edge Y (scale m)) g) L M x) (i : ZMod n) (z : Y) :
    g i z - g i 0 = (p i).pull z :=
  law_of_quiet hn hm ha hh.ne' ((Stretch.split _ p).global_hidden
    (Stretch.smooth _ _) hv hg hx hl hh he) i z

theorem germ_parameters [Nontrivial Y] (hn : 4 ≤ n) (hm : ∀ i, 0 < m i)
    (ha : 0 < (p a).rest) (hl : h ∈ closure L) (hh : 0 < h)
    (hx : Stretch.force (edge Y (scale m)) p x = 0)
    (he : SameGerm (Stretch.force (edge Y (scale m)) p)
      (Stretch.force (edge Y (scale m)) q) L M x) :
    ∀ i, Stretch.Same (p i) (q i) := by
  let J := edge Y (scale m)
  intro i
  rw [← Stretch.same_iff (Y := Y)]
  funext z
  have e := germ_law hn hm ha hl hh (Stretch.split J q).work (Stretch.smooth J q) hx he i z
  simpa [Stretch.pull_zero] using e.symm

end MassCycle

assert_kernel_only MassCycle.law_of_quiet
assert_kernel_only MassCycle.patch
assert_kernel_only MassCycle.germ_law
assert_kernel_only MassCycle.germ_parameters

end TetraStereo.Engine.RingSaddle.Passage
end
