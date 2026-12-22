import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteExtremum

/-!
# The first unresolved moment defines a homogeneous potential
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n j : ℕ}
    {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem term_deriv (m : ℕ) (J : X →L[ℝ] Y) (x z : X) (c : ℝ) :
    HasDerivAt (fun t : ℝ => c * (‖J (x+t • z)‖^2)^(m+1))
      (2*((m+1:ℕ):ℝ)*(c * (‖J x‖^2)^m * ⟪J z,J x⟫_ℝ)) 0 := by
  have a : HasDerivAt (fun t : ℝ => J (x+t • z)) (J z) 0 := by
    simpa only [map_add,map_smul,one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (J z)).const_add (J x)
  have b := ((a.inner ℝ a).pow (m+1)).const_mul c
  simp only [Pi.pow_apply,zero_smul,add_zero,real_inner_self_eq_norm_sq,
    real_inner_comm (J z) (J x),Nat.add_sub_cancel] at b
  convert b using 1
  ring

theorem delta_stationary (he : Valid J I e) (hf : Valid J K f)
    (ne : ∃ y, delta I e H K f P (j+1) 0 y ≠ 0) :
    ∃ x, x ≠ 0 ∧ ∃ l : ℝ, l ≠ 0 ∧ delta I e H K f P (j+1) 0 x = l • x := by
  let c := fun i => coeff j * (mom I e i j - mom K f i j)
  let u := fun x => ∑ i, c i * (‖J i x‖^2)^(j+2)
  have cu : Continuous u := by unfold u; fun_prop
  apply stationary (j+2) cu (by omega) _ _ ne
  · intro s x
    unfold u
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
      ring
  intro x z
  rw [delta_read he hf,inner_sum,Finset.mul_sum]
  simp only [real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => term_deriv (j+1) (J i) x z (c i)

theorem delta_zero (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0) (hj : j < 2)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (hu : AtRest (2*(j+1)+1+4) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hs : Strip (2*(j+1)+1+1) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (support : ∀ x, fderiv ℝ (posMap (splitField I e H hh).complete |h|) (0,0)
      (0,delta I e H K f P (j+1) 0 x) = 0) :
    ∀ x, delta I e H K f P (j+1) 0 x = 0 := by
  by_contra! ne
  obtain ⟨x,hx,l,hl,hd⟩ := delta_stationary he hf ne
  have e := support x
  rw [hd,show ((0:X),l • x) = l • ((0:X),x) by simp [Prod.smul_mk],map_smul] at e
  exact hx (stationary_zero he hf hh hp cn hn hj lo hu hs ((smul_eq_zero.mp e).resolve_left hl)
    hl hd)

assert_kernel_only term_deriv
assert_kernel_only delta_stationary
assert_kernel_only delta_zero

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
