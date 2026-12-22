import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefExchangeSix

/-!
# Seventh order is necessary on a simple ring with four positive rest parameters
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


variable [Nontrivial Y]

theorem distinct :
    observation (force (Y := Y) 1) {2*π} ≠ observation (force (-1)) {2*π} := by
  intro h
  have hm : ∀ i : ZMod 4, (0:ℝ) < (fun _ => (1:ℝ)) i := fun _ => one_pos
  have ht : (2:ℝ)*π ≠ 0 := by positivity
  have eq := MassCycle.parameters (Y := Y) (p := laws 1) (q := laws (-1))
    (by decide) hm (active 1 0) (subset_closure (mem_singleton _)) ht h 1
  have ha := eq.2.2 (active 1 1)
  change a 1 1 = a (-1) 1 at ha
  norm_num [a,show (1:ZMod 4) ≠ -1 by decide] at ha

theorem jet_iff (c d : ZMod 4) :
    observation (force (Y := Y) c) {2*π} = observation (force d) {2*π} ↔
    SameJet ((spec (Y := Y) c).atTime (2*π)) ((spec d).atTime (2*π)) := by
  have hz : (0 : Positions 4 Y →L[ℝ] Positions 4 Y).toLinearMap.IsSymmetric :=
    fun x y => by change ⟪(0 : Positions 4 Y),y⟫_ℝ = ⟪x,0⟫_ℝ; simp
  have hp : (0:ℝ) < 2*π := by positivity
  have h := (tested Y).seventh (I := Finset.univ) (I' := Finset.univ)
    (e := spring c) (f' := spring d) (fun _ => rfl) (fun _ => rfl)
    hz hz (mem_singleton _) hp.ne'
  simp only [mem_singleton_iff,forall_eq,abs_of_pos hp] at h
  generalize spec (Y := Y) c = cs
  generalize spec (Y := Y) d = ds
  revert cs ds
  rw [representation,representation]
  exact fun _ _ => h

theorem seventh :
    iteratedFDeriv ℝ 7 ((spec (Y := Y) 1).atTime (2*π)) 0 ≠
      iteratedFDeriv ℝ 7 ((spec (Y := Y) (-1)).atTime (2*π)) 0 := by
  intro e
  apply distinct (Y := Y)
  apply (jet_iff 1 (-1)).mpr
  intro i hi
  rcases hi.eq_or_lt with h|h
  · exact h.symm ▸ e
  · exact six 1 i (by omega)

/-- The first difference occurs exactly at order seven on a simple
ring, with four positive rest parameters and all labels retained. -/
theorem sharp :
    (∀ i ≤ 6, iteratedFDeriv ℝ i ((spec (Y := Y) 1).atTime (2*π)) 0 =
      iteratedFDeriv ℝ i ((spec (Y := Y) (-1)).atTime (2*π)) 0) ∧
    iteratedFDeriv ℝ 7 ((spec (Y := Y) 1).atTime (2*π)) 0 ≠
      iteratedFDeriv ℝ 7 ((spec (Y := Y) (-1)).atTime (2*π)) 0 ∧
    observation (force (Y := Y) 1) {2*π} ≠ observation (force (-1)) {2*π} :=
  ⟨six 1,seventh,distinct⟩

end MassCycle.Square.Exchange

assert_kernel_only MassCycle.Square.Exchange.distinct
assert_kernel_only MassCycle.Square.Exchange.jet_iff
assert_kernel_only MassCycle.Square.Exchange.seventh
assert_kernel_only MassCycle.Square.Exchange.sharp

end TetraStereo.Engine.RingSaddle.Passage
end
