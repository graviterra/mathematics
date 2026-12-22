import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportTests
import TetraStereo.Engine.RingRotorRefCyclesRay
import TetraStereo.Engine.RingRotorRefCyclesCoeff

/-!
# Single-velocity elimination in the cubic and quintic layers
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal
namespace Extended

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n j : ℕ}
    {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

theorem vanish (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (hu : AtRest (2*(j+1)+1+4) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hs : Strip (2*(j+1)+1+1) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hj : j < 2) (x : X) :
    delta I e H K f P (j+1) 0 x = 0 := by
  obtain ⟨B,cb,modes,test⟩ := rays he hf hh hp cn hn lo hu hs
  obtain ⟨g⟩ := jet_form he hf H P j
  have a := splitField I e H hh
  have c := mixed_cubic (Finset.univ.sigma I) (fun i => e i.1 i.2) H
  have sy : (near I e H).toLinearMap.IsSymmetric :=
    derivative_symmetric a.work a.regular (c.derivative a.regular)
  let S := VBlock (posMap a.complete |h|) (0,0)
  have ker (x : X) : S x = 0 → delta I e H K f P (j+1) 0 x = 0 :=
    on_kernel he hf hh hp cn hn lo hu hs
  by_contra nx
  have nz : g.D.curryLeft (delta I e H K f P (j+1) 0 x) (fun _ => x) ≠ 0 := by
    rw [g.first,ne_eq,inner_self_eq_zero]
    exact nx
  rw [ContinuousMultilinearMap.curryLeft_apply] at nz
  obtain ⟨v,w,ev,ne⟩ := eigen_word sy nz
  let u := fun i => Classical.choice (Clock.wave_exists (w i))
  have tests := g.tests cb ker u (h := |h|) (fun i => modes _ _ (u i) (ev i))
    (fun i k => test _ _ _ _ (u i) (u k) (ev i) (ev k)) ne
  exact no_mode (no_coeff (by omega)) 0 tests (abs_pos.mpr hn)

assert_kernel_only vanish

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
