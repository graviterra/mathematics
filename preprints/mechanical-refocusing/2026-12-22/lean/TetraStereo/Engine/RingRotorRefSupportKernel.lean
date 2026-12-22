import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportInvariant

/-!
# The leading discrepancy vanishes on the entire impulse kernel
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

theorem on_kernel (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (hu : AtRest (2*(j+1)+1+4) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hs : Strip (2*(j+1)+1+1) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hx : fderiv ℝ (posMap (splitField I e H hh).complete |h|) (0,0) (0,x) = 0) :
    delta I e H K f P (j+1) 0 x = 0 := by
  let W := LinearMap.ker (VBlock (posMap (splitField I e H hh).complete |h|) (0,0)).toLinearMap
  let d := fun y : W => (⟨delta I e H K f P (j+1) 0 (y : X),
    invariant (x := (y : X)) he hf hh hp cn lo hu hs y.property⟩ : W)
  let c := fun i => coeff j * (mom I e i j - mom K f i j)
  let u := fun y : W => ∑ i, c i * (‖J i (y : X)‖^2)^(j+2)
  have cu : Continuous u := by unfold u; fun_prop
  by_contra ne
  have nz : ∃ y, d y ≠ 0 := ⟨⟨x,hx⟩,fun eq => ne (congrArg W.subtype eq)⟩
  suffices ex : ∃ y, y ≠ 0 ∧ ∃ l : ℝ, l ≠ 0 ∧ d y = l • y by
    obtain ⟨y,ny,l,hl,dy⟩ := ex
    have z := no_stationary (x := (y : X)) he hf hh hp cn hn lo hu hs y.property hl
      (congrArg W.subtype dy)
    exact ny (Subtype.ext z)
  apply stationary (j+2) cu (by omega) _ _ nz
  · intro s y
    unfold u
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Submodule.coe_smul_of_tower,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
      ring
  intro y z
  change HasDerivAt _ (2*((j+2:ℕ):ℝ)*⟪(z : X),delta I e H K f P (j+1) 0 (y : X)⟫_ℝ) _
  rw [delta_read he hf,inner_sum,Finset.mul_sum]
  simp only [real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => term_deriv (j+1) (J i) y z (c i)

assert_kernel_only on_kernel

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
