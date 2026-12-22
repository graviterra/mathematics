import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportPolar
import TetraStereo.Engine.RingRotorRefSupportKernel

/-!
# A symmetric tensor for the force discrepancy and its variation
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

structure JetForm (d : X → X) (m : ℕ) where
  D : X [×(m+2)]→L[ℝ] ℝ
  sym : Sym D
  first : ∀ z x, D.curryLeft z (fun _ => x) = ⟪z,d x⟫_ℝ
  second : ∀ z y x, ((m:ℝ)+1) * (D.curryLeft z).curryLeft y (fun _ => x) =
    ⟪z,fderiv ℝ d x y⟫_ℝ

omit [FiniteDimensional ℝ X] in
theorem form {m : ℕ} {u : X → ℝ} {d : X → X}
    (hu : ContDiff ℝ ω u) (hom : ∀ (t : ℝ) x, u (t • x) = t^(m+2) * u x)
    (hd : Differentiable ℝ d)
    (der : ∀ x z, HasDerivAt (fun t : ℝ => u (x+t • z))
      (((m:ℝ)+2)*⟪z,d x⟫_ℝ) 0) : Nonempty (JetForm d m) := by
  let D := (((m+2).factorial:ℝ)⁻¹) • iteratedFDeriv ℝ (m+2) u 0
  have sym : Sym D := by
    intro v σ
    simp only [D,ContinuousMultilinearMap.smul_apply,
      hu.contDiffAt.iteratedFDeriv_comp_perm v σ]
  have init (x : X) : D (fun _ => x) = u x := by
    unfold D
    rw [ContinuousMultilinearMap.smul_apply,diagonal hu hom,smul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]
  have fst (z x : X) : D.curryLeft z (fun _ => x) = ⟪z,d x⟫_ℝ := by
    have a := sym.variation x z
    simp only [init,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at a
    exact mul_left_cancel₀ (by positivity) (a.unique (der x z))
  refine ⟨D,sym,fst,fun z y x => ?_⟩
  have a := (sym.curry z).variation x y
  simp only [fst] at a
  have b : HasDerivAt (fun t : ℝ => x+t • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have c := (hd x).hasFDerivAt.comp_hasDerivAt_of_eq 0 b (by simp)
  exact a.unique ((innerSL ℝ z).hasFDerivAt.comp_hasDerivAt 0 c)

theorem jet_form (he : Valid J I e) (hf : Valid J K f) (H P : X →L[ℝ] X) (j : ℕ) :
    Nonempty (JetForm (delta I e H K f P (j+1) 0) (2*(j+1))) := by
  let c := fun i => coeff j * (mom I e i j - mom K f i j)
  let u := fun x => ∑ i, c i * (‖J i x‖^2)^(j+2)
  have cu : ContDiff ℝ ω u := ContDiff.sum fun i _ =>
    contDiff_const.mul (((J i).contDiff.norm_sq ℝ).pow _)
  have cd : ContDiff ℝ 1 (delta I e H K f P (j+1) 0) :=
    (delta_smooth _ _ _ _ _ _ _).comp (contDiff_const.prodMk contDiff_id)
  apply form cu _ (cd.differentiable one_ne_zero)
  · intro x z
    rw [delta_read he hf,inner_sum,show ((2*(j+1) : ℕ):ℝ)+2 = 2*((j+2:ℕ):ℝ) by
        push_cast; ring,Finset.mul_sum]
    simp only [real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => term_deriv (j+1) (J i) x z (c i)
  intro s x
  unfold u
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
    ring

assert_kernel_only JetForm
assert_kernel_only form
assert_kernel_only jet_form

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
