import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigidityCurvature
import TetraStereo.Engine.RingRotorRefRigidityMean
import TetraStereo.Engine.RingRotorRefRigidityZero
import TetraStereo.Engine.RingRotorRefVolumeLaw

/-! # The smooth volume criterion and global isotropic rigidity -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F : X → X} {V : X → ℝ} {τ ν : ℝ}

open Real
open scoped symmDiff

omit [FiniteDimensional ℝ X] in
/-- No analyticity is used. Equality of the two potentials implies equality
of the full force fields by differentiation in each direction. -/
theorem of_quadratic (hf : ContDiff ℝ 1 F) (hw : Work F V) (e : V = quadratic F) :
    F = ⇑(fderiv ℝ F 0) := by
  let A := fderiv ℝ F 0
  funext x
  have pair (y : X) : ⟪F x,y⟫_ℝ = ⟪A x,y⟫_ℝ := by
    have dl : HasDerivAt (fun s : ℝ => x+s • y) y 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
    have da : HasDerivAt (fun s : ℝ => A (x+s • y)) (A y) 0 :=
      A.hasFDerivAt.comp_hasDerivAt _ dl
    have dv := (hw _).comp_hasDerivAt _ dl
    rw [e] at dv
    have h := dv.unique ((da.inner ℝ dl).neg.div_const 2)
    change ⟪-F (x+(0:ℝ) • y), y⟫_ℝ =
      -(⟪A (x+(0:ℝ) • y),y⟫_ℝ + ⟪A y,x+(0:ℝ) • y⟫_ℝ)/2 at h
    simp only [zero_smul,add_zero,inner_neg_left] at h
    have u : ⟪A y,x⟫_ℝ = ⟪A x,y⟫_ℝ := Census.symmetric hw hf 0 y x
    linarith
  exact ext_inner_right ℝ pair

variable [MeasurableSpace X] [BorelSpace X] {E : ℝ}

theorem signed_defect (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ) (hE : 0 < E) :
    (∫ z in shell (quadratic F) E, (V z.1 - quadratic F z.1)) =
      ∫ z in shell (quadratic F) E ∆ shell V E, |H V z - E| := by
  obtain ⟨m,e⟩ := volume_law hc hf hw v0 he ht hE
  exact defect (quadratic_cont F) hw.diff.continuous (quadratic_bound hc hf hw v0 he ht)
    (coercive hc hf hw v0 he ht) ht m.symm e.symm

theorem signed_rigidity (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (test : ∀ E : ℝ, 0 < E → (∫ z in shell (quadratic F) E, (V z.1 - quadratic F z.1)) ≤ 0) :
    V = quadratic F ∧ F = ⇑(fderiv ℝ F 0) := by
  have e := coincide (quadratic_cont F) hw.diff.continuous (quadratic_bound hc hf hw v0 he ht)
    (coercive hc hf hw v0 he ht) ht (fun E hE => by
      rw [← signed_defect hc hf hw v0 he ht hE]; exact test E hE)
  exact ⟨e,of_quadratic hf hw e⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem smooth_isotropic (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (hn : 0 < ν) (hl : ∀ x, fderiv ℝ F 0 x = (-(ν^2)) • x) :
    (∀ x, V x = ν^2 * ‖x‖^2 / 2) ∧ (∀ x, F x = (-(ν^2)) • x) := by
  rcases subsingleton_or_nontrivial X with sub|inst
  · exact ⟨fun x => by simp [sub.elim x 0,v0],fun x => sub.elim _ _⟩
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  have step := (Period.minimal_step hc hf he ht hn hl).2.2
  have pos : 0 < π/ν := by positivity
  have a := quadratic_bound hc hf hw v0 step pos
  have b : Bound V (π/ν) := coercive hc hf hw v0 step pos
  have eq : quadratic F = V := by
    apply coincide hw.diff.continuous (quadratic_cont _) b a pos
    intro E hE
    obtain ⟨m,e⟩ := volume_law hc hf hw v0 step pos hE
    rw [← defect hw.diff.continuous (quadratic_cont _) b a pos m e]
    exact mean_error hc hf hw v0 step pos hn (mul_div_cancel₀ _ hn.ne') hl hE
  refine ⟨fun x => ?_,fun x => (congrFun (of_quadratic hf hw eq.symm) x).trans (hl x)⟩
  rw [← eq]
  simp [quadratic,hl,real_inner_smul_left]

omit [MeasurableSpace X] [BorelSpace X] in
theorem smooth_below_third (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (upper : ∀ x : X, x ≠ 0 → -⟪fderiv ℝ F 0 x,x⟫_ℝ < 9*(π/τ)^2 * ‖x‖^2) :
    (∀ x, V x = (π/τ)^2 * ‖x‖^2 / 2) ∧ (∀ x, F x = (-((π/τ)^2)) • x) :=
  smooth_isotropic hc hf hw v0 he ht (by positivity) (curvature hc hf hw v0 he ht upper)

assert_kernel_only of_quadratic
assert_kernel_only signed_defect
assert_kernel_only signed_rigidity
assert_kernel_only smooth_isotropic
assert_kernel_only smooth_below_third

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
