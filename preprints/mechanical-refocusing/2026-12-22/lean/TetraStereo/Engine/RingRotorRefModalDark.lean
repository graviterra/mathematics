import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalProbe

/-! # The quadratic response determines detector silence along the entire impulse -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

theorem tail_entry (he : Valid J I e) (x z : X) :
    ⟪z,fderiv ℝ (tail I e 0 0) x z⟫_ℝ =
      coeff 0 * ∑ i, mom I e i 0 * entry 0 (J i) x z := by
  have hf : Valid J (fun _ => ∅) e := fun i u hu => by simp at hu
  have a := delta_entry he hf 0 0 0 x z
  have b : delta I e 0 (fun _ => ∅) e 0 1 0 = tail I e 0 0 := by
    funext w
    simp [delta,layer,tail]
  rw [b] at a
  rw [Finset.mul_sum]
  simpa only [mom, ScaleMoments.moment,Finset.sum_empty,sub_zero,mul_assoc] using a

theorem probe_dark (he : Valid J I e) (hh : 0 < h) (m : Motion P q p) (q0 : q 0 = 0)
    (hz : (∫ t in (0:ℝ)..h, -⟪q t,fderiv ℝ (tail I e 0 0) (p t) (q t)⟫_ℝ) = 0) :
    ∀ t ∈ Icc 0 h, det I e (q t) = 0 := by
  let W := fun t => ∑ i, mom I e i 0 * entry 0 (J i) (p t) (q t)
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (m.velocity t).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (m.position t).continuousAt
  have cw : Continuous W := by unfold W entry; fun_prop
  have m0 (i : ι) : 0 ≤ mom I e i 0 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (weight_pos _).le (by simp)
  have h0 (t : ℝ) (i : ι) (_ : i ∈ Finset.univ) :
      0 ≤ mom I e i 0 * entry 0 (J i) (p t) (q t) := by
    apply mul_nonneg (m0 i)
    unfold entry
    positivity
  have hs (t : ℝ) (ht : t ∈ Icc 0 h) : W t = 0 := by
    by_contra bad
    have hw := intervalIntegral.integral_pos hh cw.continuousOn
      (fun t _ => Finset.sum_nonneg (h0 t))
      ⟨t,ht,lt_of_le_of_ne (Finset.sum_nonneg (h0 t)) (Ne.symm bad)⟩
    simp_rw [tail_entry he] at hz
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at hz
    exact (neg_ne_zero.mpr (mul_ne_zero (coeff_ne 0) hw.ne')) hz
  intro t ht
  apply (detector_iff _ _).mpr
  rintro ⟨i,u⟩ hi
  have hu : u ∈ I i := (Finset.mem_sigma.mp hi).2
  rw [(he i u hu).1]
  have mp : 0 < mom I e i 0 := Finset.sum_pos'
    (fun v _ => mul_nonneg (weight_pos _).le (by simp)) ⟨u,hu,by simpa using weight_pos (e i u)⟩
  have zz (s : ℝ) (h' : s ∈ Icc 0 h) : ⟪J i (p s), J i (q s)⟫_ℝ = 0 := by
    have a := (Finset.sum_eq_zero_iff_of_nonneg (h0 s)).mp (hs s h') i (Finset.mem_univ i)
    have b := (mul_eq_zero.mp a).resolve_left mp.ne'
    simp only [entry,pow_zero,Nat.cast_zero,pow_one,zero_add,mul_one] at b
    have sp := mul_nonneg (sq_nonneg ‖J i (p s)‖) (sq_nonneg ‖J i (q s)‖)
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have der (s : ℝ) (hs' : s ∈ Set.uIcc (0:ℝ) t) :
      HasDerivAt (fun s => ⟪J i (q s), J i (q s)⟫_ℝ) 0 s := by
    rw [uIcc_of_le ht.1] at hs'
    have a := (J i).hasFDerivAt.comp_hasDerivAt s (m.position s)
    simpa only [Function.comp_def,real_inner_comm (J i (p s)) (J i (q s)),
      zz s ⟨hs'.1,hs'.2.trans ht.2⟩,zero_add] using a.inner ℝ a
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt der
    (intervalIntegrable_const (a := (0:ℝ)) (b := t))
  simpa [q0,inner_self_eq_zero] using d.symm

assert_kernel_only tail_entry
assert_kernel_only probe_dark
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
