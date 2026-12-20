import TetraStereo.Combinatorics.SeedConvolution

/-! The two unit-norm readings of a bit at squared distance four are
opposites almost surely. The distance suffices even before centering.
Both marginal moment hypotheses for harmonic rows follow after centering
the first coordinate. -/
namespace Graviterra.Seed
open MeasureTheory Harmonic
noncomputable section
variable {P : Measure Plane}

private lemma unitLp {α : Type} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : Measurable f) (u : (∫ z, f z ^ 2 ∂ν) = 1) : MemLp f 2 ν := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  exact Integrable.of_integral_ne_zero (by rw [u]; norm_num)

/-- The defect in squared distance from the maximum is the exact
squared norm of the residual. The nonzero moments already force
integrability of both squares. -/
theorem residualMass
    (x : (∫ z, z.1^2 ∂P) = 1) (y : (∫ z, z.2^2 ∂P) = 1) :
    (∫ z, (z.1+z.2)^2 ∂P) + (∫ z, (z.1-z.2)^2 ∂P) = 4 := by
  have lx := unitLp measurable_fst x
  have ly := unitLp measurable_snd y
  have pos : Integrable (fun z => (z.1+z.2)^2) P := (lx.add ly).integrable_sq
  have neg : Integrable (fun z => (z.1-z.2)^2) P := (lx.sub ly).integrable_sq
  have ix : Integrable (fun z => z.1^2) P := lx.integrable_sq
  have iy : Integrable (fun z => z.2^2) P := ly.integrable_sq
  rw [← integral_add pos neg]
  have e (z : Plane) : (z.1+z.2)^2 + (z.1-z.2)^2 = 2 * (z.1^2+z.2^2) := by ring
  simp_rw [e]
  rw [integral_const_mul,integral_add ix iy,x,y]
  norm_num

theorem antipodal
    (x : (∫ z, z.1^2 ∂P) = 1) (y : (∫ z, z.2^2 ∂P) = 1)
    (d : (∫ z, (z.1-z.2)^2 ∂P) = 4) :
    ∀ᵐ z ∂P, z.2 = -z.1 := by
  have lx := unitLp measurable_fst x
  have ly := unitLp measurable_snd y
  have pos : Integrable (fun z => (z.1+z.2)^2) P := (lx.add ly).integrable_sq
  have zero : (∫ z, (z.1+z.2)^2 ∂P) = 0 := by linarith only [residualMass x y, d]
  have ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) pos).mp zero
  filter_upwards [ae] with z hz
  have t : z.1 + z.2 = 0 := sq_eq_zero_iff.mp hz
  linarith only [t]

theorem scaledAntipode
    (x : (∫ z, z.1^2 ∂P) = 1) (y : (∫ z, z.2^2 ∂P) = 1)
    (d : (∫ z, (z.1-z.2)^2 ∂P) = 4) (a b : ℝ) :
    P.map (fun z => (a*z.1,b*z.2)) = atom (P.map Prod.fst) a (-b) := by
  rw [atom,Measure.map_map (by fun_prop) measurable_fst]
  apply Measure.map_congr
  filter_upwards [antipodal x y d] with z h
  simp [h]

theorem oppositeLaw
    (x : (∫ z, z.1^2 ∂P) = 1) (y : (∫ z, z.2^2 ∂P) = 1)
    (d : (∫ z, (z.1-z.2)^2 ∂P) = 4) :
    P = (P.map Prod.fst).map fun t => (t,-t) := by
  simpa [atom] using scaledAntipode x y d 1 1

private theorem marginalMoments {f : Plane → ℝ} (hf : Measurable f)
    (m : (∫ z, f z ∂P) = 0) (u : (∫ z, f z ^ 2 ∂P) = 1) :
    Moments (P.map f) 1 where
  square := (memLp_map_measure_iff measurable_id.aestronglyMeasurable hf.aemeasurable).mpr
    (unitLp hf u)
  mean := by rw [integral_map hf.aemeasurable (by fun_prop)]; exact m
  second := by rw [integral_map hf.aemeasurable (by fun_prop),u]; simp

/-- Centering just one signed coordinate centers both of them. -/
theorem antipodeMoments
    (x : (∫ z, z.1^2 ∂P) = 1) (y : (∫ z, z.2^2 ∂P) = 1)
    (d : (∫ z, (z.1-z.2)^2 ∂P) = 4) (m : (∫ z, z.1 ∂P) = 0) :
    Moments (P.map Prod.fst) 1 ∧ Moments (P.map Prod.snd) 1 := by
  refine ⟨marginalMoments measurable_fst m x,marginalMoments measurable_snd ?_ y⟩
  calc
    (∫ z, z.2 ∂P) = ∫ z, -z.1 ∂P := integral_congr_ae (antipodal x y d)
    _ = 0 := by rw [integral_neg,m,neg_zero]

#print axioms antipodeMoments
#print axioms residualMass
#print axioms antipodal
#print axioms scaledAntipode
#print axioms oppositeLaw
end
end Graviterra.Seed
