import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigidityArc
import TetraStereo.Engine.RingRotorRefVolumeMean
import TetraStereo.Engine.RingRotorRefRoutePeriodExact

/-! # Energy comparison for an isotropic variational equation -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {F : X → X} {U V : X → ℝ} {τ ν E : ℝ}

open Real

theorem mean_position (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (hn : 0 < ν) (hs : ν*τ = π) (E : ℝ) :
    ν^2 * (∫ z in shell V E, ‖z.1‖^2) ≤ ∫ z in shell V E, H V z := by
  have b : Bound V τ := coercive hc hf hw v0 he ht
  let a := fun z => ν^2 * ∫ t in (0:ℝ)..τ, ‖(hc.flow z t).1‖^2
  have k (z : X × X) : a z ≤ τ * H V z := by
    have m := hc.run z
    have l := arc ht hn hs m.position
      (continuous_iff_continuousAt.mpr (fun t => (m.velocity t).continuousAt))
      (by rw [hc.start]; exact congrArg Prod.fst (congrFun he z))
    exact l.trans_eq (kinetic_identity hc hf hw v0 he z)
  have n (z) : 0 ≤ a z := mul_nonneg (sq_nonneg _)
    (intervalIntegral.integral_nonneg_of_forall ht.le fun _ => sq_nonneg _)
  have r := integral_mono_of_nonneg
    (μ := volume.restrict (shell V E)) (f := a) (g := fun z => τ*H V z)
    (Eventually.of_forall n)
    ((b.integrable ht E (H_cont hw.diff.continuous)).const_mul _) (Eventually.of_forall k)
  unfold a at r
  rw [integral_const_mul,integral_const_mul,mean hc hf hw b ht E
    (g := fun z => ‖z.1‖^2) (by fun_prop),mul_left_comm] at r
  exact le_of_mul_le_mul_left r ht

theorem mean_error (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (hn : 0 < ν) (hs : ν*τ = π) (hl : ∀ x, fderiv ℝ F 0 x = (-(ν^2)) • x)
    (hp : 0 < E) :
    (∫ z in shell V E, (quadratic F z.1 - V z.1)) ≤ 0 := by
  have b : Bound V τ := coercive hc hf hw v0 he ht
  have h := mean_kinetic hc hf hw v0 he ht hp
  have l := mean_position hc hf hw v0 he ht hn hs E
  have e : (∫ z in shell V E, H V z) =
      (∫ z in shell V E, ‖z.2‖^2) / 2 + ∫ z in shell V E, V z.1 := by
    unfold H kinetic
    rw [integral_add _ _,integral_div]
    · exact b.integrable ht E (by fun_prop)
    · exact b.integrable ht E (hw.diff.continuous.comp continuous_fst)
  have q (x : X) : quadratic F x = ν^2 * ‖x‖^2 / 2 := by
    simp [quadratic,hl,real_inner_smul_left]
  have i : IntegrableOn (fun z => quadratic F z.1) (shell V E) :=
    b.integrable ht E ((quadratic_cont F).comp continuous_fst)
  have j : IntegrableOn (fun z => V z.1) (shell V E) :=
    b.integrable ht E (hw.diff.continuous.comp continuous_fst)
  rw [integral_sub i j]
  simp_rw [q]
  rw [integral_div,integral_const_mul]
  linarith only [e,h,l]

assert_kernel_only mean_position
assert_kernel_only mean_error

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
