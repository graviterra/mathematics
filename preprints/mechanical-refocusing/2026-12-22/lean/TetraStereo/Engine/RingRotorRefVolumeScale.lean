import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumePower
import TetraStereo.Engine.RingRotorRefVolumeBlowup

/-!
# Normalization by the quadratic tangent Hamiltonian
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace ContDiff



variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {V : X → ℝ} {τ E : ℝ}
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem gap_scaled (V : X → ℝ) (E : ℝ) {s : ℝ} (hs : 0 < s) (z : X × X) :
    gap (scaled V s) E z = (s^2)⁻¹ * gap V (s^2*E) (s • z) := by
  rw [← div_eq_inv_mul,eq_div_iff (by positivity),mul_comm,gap,gap,
    mul_max_of_nonneg _ _ (sq_nonneg _),mul_zero]
  congr 1
  unfold H kinetic scaled
  simp only [Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp

theorem J_scaled (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    {s : ℝ} (hE : 0 < E) (hs : 0 < s) :
    J (scaled V s) E = J V E := by
  calc
    J (scaled V s) E = (s^2)⁻¹ * ((s^(Module.finrank ℝ X+Module.finrank ℝ X))⁻¹ *
        J V (s^2*E)) := by
      unfold J
      simp_rw [gap_scaled V E hs]
      haveI : Measure.IsAddHaarMeasure (volume : Measure (X × X)) :=
        inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure X).prod (volume : Measure X)))
      rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
        (gap V (s^2*E)) s (hR:=hs.le),smul_eq_mul,Module.finrank_prod]
    _ = _ := by
      rw [J_scale hc hf hw v0 he ht hE hs,← two_mul,pow_mul,pow_succ' (s^2)]
      field_simp

theorem J_eq_quadratic (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (hE : 0 < E) : J V E = J (quadratic F) E := by
  refine tendsto_nhds_unique ?_ (J_limit hc hf hw v0 he ht hE)
  exact tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (J_scaled hc hf hw v0 he ht hE hs).symm)

assert_kernel_only gap_scaled
assert_kernel_only J_scaled
assert_kernel_only J_eq_quadratic



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
