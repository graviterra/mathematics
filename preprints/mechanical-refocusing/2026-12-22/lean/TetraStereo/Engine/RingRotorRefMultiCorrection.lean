import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMultiRecover

/-! # Recovering the nonlinear force and its linear correction -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I : ι → Finset ℝ} {e : ι → ℝ → Bond X Y} {H : X →L[ℝ] X}
    {K : ι → Finset ℝ} {f : ι → ℝ → Bond X Y} {P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y}


omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem Same.data (he : Valid J I e) (hf : Valid J I f) (hs : Same I e I f)
    (i : ι) (u : ℝ) (hu : u ∈ I i) :
    (e i u).J = (f i u).J ∧ (e i u).a = (f i u).a ∧
      (e i u).k * (e i u).rest = (f i u).k * (f i u).rest := by
  have ha := (sq_eq_sq₀ (e i u).ha.le (f i u).ha.le).mp
    (inv_injective ((he i u hu).2.trans (hf i u hu).2.symm))
  have hh := hs.2 i u hu
  rw [weight,weight,ha] at hh
  exact ⟨(he i u hu).1.trans (hf i u hu).1.symm,ha,
    (div_left_inj' (pow_ne_zero _ (f i u).ha.ne')).mp hh⟩

theorem Same.linear (he : Valid J I e) (hf : Valid J K f) (hs : Same I e K f)
    (H P : X →L[ℝ] X) (x : X) :
    near I e H x - near K f P x = (H + det I e) x - (P + det K f) x := by
  have eq := hs.1
  subst K
  have a (i : ι) (u : ℝ) (hu : u ∈ I i) :
      (e i u).near x - (e i u).linear x = (f i u).near x - (f i u).linear x := by
    obtain ⟨b,c,d⟩ := hs.data he hf i u hu
    simp only [Bond.near,ContinuousLinearMap.add_apply,add_sub_cancel_left,b,c,d]
  have b := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i (_ : i ∈ Finset.univ) => Finset.sum_congr rfl (a i))
  simp only [near,nearMatrix,det,detector,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,Finset.sum_sigma]
  simp only [Finset.sum_sub_distrib] at b
  rw [sub_eq_sub_iff_sub_eq_sub, add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  exact b


theorem Same.nonlinear (he : Valid J I e) (hf : Valid J K f) (hs : Same I e K f)
    (H P : X →L[ℝ] X) :
    field I e H - (⇑(H + det I e)) = field K f P - (⇑(P + det K f)) := by
  have eq := hs.1
  subst K
  funext x
  simp only [Pi.sub_apply,field,mixed,Finset.sum_apply,det,detector,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,add_sub_add_left_eq_sub,Finset.sum_sigma,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨b,c,d⟩ := hs.data he hf i u hu
  simp only [Bond.force,add_sub_cancel_left,Bond.r,b,c,d]

assert_kernel_only Same.linear
assert_kernel_only Same.nonlinear
end TetraStereo.Engine.RingSaddle.Passage.Multi
end

