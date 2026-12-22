import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefVolumeBall
import TetraStereo.Engine.RingRotorRefVolumeRay

/-!
# The ellipsoidal mean criterion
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

theorem angular_shell [Nontrivial X] {f Q : X → ℝ} (c : Continuous f)
    (b : Bound Q τ) (ht : 0 < τ) (cq : Continuous Q)
    (L : X ≃L[ℝ] X) (q : ∀ x, Q (L x) = kinetic x)
    (h : ∀ r : ℝ, 0 < r → angular (f ∘ L) r ≤ 0) (E : ℝ) :
    (∫ z in shell Q E, f z.1) ≤ 0 := by
  let g := (shell Q E).indicator (fun z => f z.1)
  have i : Integrable g (volume.prod volume) :=
    (integrable_indicator_iff (shell_measurable cq E)).mpr
      (b.integrable ht E (c.comp continuous_fst))
  rw [← integral_indicator (shell_measurable cq E)]
  change (∫ z, g z ∂volume.prod volume) ≤ 0
  rw [integral_prod_symm _ i]
  apply integral_nonpos
  intro p
  have eq (x : X) : g (x,p) = {x | Q x < E - kinetic p}.indicator f x := by
    have k : (x,p) ∈ shell Q E ↔ Q x < E - kinetic p := by
      change kinetic p + Q x < E ↔ _
      constructor <;> intro hk <;> linarith
    simp [g,Set.indicator,k]
  simp_rw [eq]
  exact angular_ellipsoid c L q h _

/-- Testing the discrepancy on all level ellipsoids suffices for every phase sublevel. -/
theorem angular_criterion (hc : Complete F) (hf : ContDiff ℝ 1 F) (hw : Work F V)
    (v0 : V 0 = 0) (he : hc.atTime τ = fun z => -z) (ht : 0 < τ)
    (L : X ≃L[ℝ] X) (q : ∀ x, quadratic F (L x) = kinetic x)
    (h : ∀ r : ℝ, 0 < r → angular ((V - quadratic F) ∘ L) r ≤ 0) (E : ℝ) :
    (∫ z in shell (quadratic F) E, V z.1 - quadratic F z.1) ≤ 0 := by
  cases subsingleton_or_nontrivial X with
  | inl e =>
    apply integral_nonpos
    intro z
    change V z.1 - quadratic F z.1 ≤ 0
    rw [e.elim z.1 0,v0]
    simp [quadratic]
  | inr e =>
    exact angular_shell (f := V - quadratic F)
      (hw.diff.continuous.sub (quadratic_cont F)) (quadratic_bound hc hf hw v0 he ht)
      ht (quadratic_cont F) L q h E

assert_kernel_only angular_shell
assert_kernel_only angular_criterion



end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
