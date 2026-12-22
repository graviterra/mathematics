import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVecLocal
import TetraStereo.Engine.RingRotorRefAssembly
import TetraStereo.Engine.RingRotorRefCycle
import TetraStereo.Engine.RingRotorRefPatchLaw

/-!
# Local bond recovery on a mass-weighted cycle

The rival uses the same edge displacements and admits an assembled potential.
It need not be analytic. The reference has one or more positive rest parameters.
The conclusion holds near each current displacement, up to a constant per edge.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.MassCycle

open Set Filter Refocus
open scoped Topology

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {n : ℕ} [NeZero n] {L M : Set ℝ} {h B : ℝ}
    {m : ZMod n → ℝ} {a : ZMod n} {p : ZMod n → Stretch}
    {g : ZMod n → Y → Y} {V : Positions n Y → ℝ}
    {x v : Positions n Y} {D : Set (Positions n Y)}

theorem near_of_quiet (hn : 4 ≤ n) (hm : ∀ i, 0 < m i) (ha : 0 < (p a).rest)
    (ht : h ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, Stretch.force (edge Y (scale m)) p y - assembled (edge Y (scale m)) g y ∈
      quiet (Stretch.stiffness (edge Y (scale m)) p) (Stretch.test (edge Y (scale m)) p) {h})
    (i : ZMod n) :
    ∀ᶠ z in 𝓝 (edge Y (scale m) i x), g i z - g i (edge Y (scale m) i x) =
      (p i).pull z - (p i).pull (edge Y (scale m) i x) :=
  (of_mass Y hn hm a).rigid_near (f := fun j => (p j).pull) he
    (fun y hy => (Stretch.test_iff _ p y).mp (quiet_dark (mem_singleton h) ht hy) a ha)
    quiet_invariant (fun j => (p j).hk.ne') i

/-- At any admitted reference launch, equality of reports on the patch
identifies each local edge increment around the launch configuration. -/
theorem patch_near (hn : 4 ≤ n) (hm : ∀ i, 0 < m i) (ha : 0 < (p a).rest)
    (hl : h ∈ closure L) (hh : 0 < h)
    (hv : Work (assembled (edge Y (scale m)) g) V)
    (hx : D ∈ 𝓝 x) (hy : D ∈ 𝓝 ((Stretch.split (edge Y (scale m)) p).complete.atTime h (x,v)).1)
    (hp : Passage.kinetic v < B)
    (hq : Passage.kinetic ((Stretch.split (edge Y (scale m)) p).complete.atTime h (x,v)).2 < B)
    (he : LocalView (Stretch.force (edge Y (scale m)) p)
      (assembled (edge Y (scale m)) g) L M D B)
    (i : ZMod n) :
    ∀ᶠ z in 𝓝 (edge Y (scale m) i x), g i z - g i (edge Y (scale m) i x) =
      (p i).pull z - (p i).pull (edge Y (scale m) i x) :=
  near_of_quiet hn hm ha hh.ne' ((Stretch.split _ p).hidden_of_admitted
    (Stretch.smooth _ _) hv hl hh hx hy hp hq he) i

/-- A single report germ at a reference equilibrium determines the changes
of every bond force in a neighborhood of its current displacement. -/
theorem germ_law_near (hn : 4 ≤ n) (hm : ∀ i, 0 < m i) (ha : 0 < (p a).rest)
    (hl : h ∈ closure L) (hh : 0 < h)
    (hv : Work (assembled (edge Y (scale m)) g) V)
    (hx : Stretch.force (edge Y (scale m)) p x = 0)
    (he : SameGerm (Stretch.force (edge Y (scale m)) p)
      (assembled (edge Y (scale m)) g) L M x) (i : ZMod n) :
    ∀ᶠ z in 𝓝 (edge Y (scale m) i x), g i z - g i (edge Y (scale m) i x) =
      (p i).pull z - (p i).pull (edge Y (scale m) i x) :=
  near_of_quiet hn hm ha hh.ne' ((Stretch.split _ p).local_hidden
    (Stretch.smooth _ _) hv hx hl hh he) i

/-- Under the germ hypothesis the rival has the same equilibrium exactly
when a single constant vector describes all local edge offsets. -/
theorem germ_equilibrium_iff (hn : 4 ≤ n) (hm : ∀ i, 0 < m i) (ha : 0 < (p a).rest)
    (hl : h ∈ closure L) (hh : 0 < h)
    (hv : Work (assembled (edge Y (scale m)) g) V)
    (hx : Stretch.force (edge Y (scale m)) p x = 0)
    (he : SameGerm (Stretch.force (edge Y (scale m)) p)
      (assembled (edge Y (scale m)) g) L M x) :
    assembled (edge Y (scale m)) g x = 0 ↔
      ∃ c : Y, ∀ i, ∀ᶠ z in 𝓝 (edge Y (scale m) i x), g i z = c + (p i).pull z := by
  have eq := (of_mass Y hn hm a).same_load_iff (fun i => (p i).pull) g x
  change assembled (edge Y (scale m)) g x = Stretch.force (edge Y (scale m)) p x ↔ _ at eq
  rw [hx] at eq
  refine eq.trans ⟨?_,?_⟩
  · rintro ⟨c,hc⟩
    refine ⟨c, fun i => ?_⟩
    filter_upwards [germ_law_near hn hm ha hl hh hv hx he i] with z hz
    exact sub_eq_iff_eq_add.mp
      ((sub_eq_sub_iff_sub_eq_sub.mp hz).trans (sub_eq_iff_eq_add.mpr (hc i)))
  · rintro ⟨c,hc⟩
    exact ⟨c, fun i => (hc i).self_of_nhds⟩

/-- At the collapsed configuration, normalization of the competing laws
at zero removes the offsets. -/
theorem germ_law_at_zero (hn : 4 ≤ n) (hm : ∀ i, 0 < m i) (ha : 0 < (p a).rest)
    (hl : h ∈ closure L) (hh : 0 < h)
    (hv : Work (assembled (edge Y (scale m)) g) V)
    (hg : ∀ i, g i 0 = 0)
    (he : SameGerm (Stretch.force (edge Y (scale m)) p)
      (assembled (edge Y (scale m)) g) L M 0) (i : ZMod n) :
    g i =ᶠ[𝓝 (0:Y)] (p i).pull := by
  have hx : Stretch.force (edge Y (scale m)) p 0 = 0 := by
    simp [Stretch.force, assembled, Stretch.pull_zero]
  simpa only [map_zero, hg, Stretch.pull_zero, sub_zero] using
    germ_law_near hn hm ha hl hh hv hx he i

assert_kernel_only near_of_quiet
assert_kernel_only patch_near
assert_kernel_only germ_law_near
assert_kernel_only germ_equilibrium_iff
assert_kernel_only germ_law_at_zero

end TetraStereo.Engine.RingSaddle.Passage.MassCycle
end
