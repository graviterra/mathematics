import TetraStereo.Combinatorics.GridPathUniform
import TetraStereo.Combinatorics.GridPathDouble

/-! # Gaussian pairs at the limit of paths

Uniform tail control preserves the two-copy equation. The limiting
Gaussian law may be singular. Neither a common Gaussian realization
nor convergence of the covariances is assumed.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory ProbabilityTheory Replication RankForcing.Table SignedSelection
noncomputable section

private lemma centered_replication {μ : Measure Plane} [IsGaussian μ]
    (h : Integrable id μ) (m : ∫ z, z ∂μ = 0) : Replicates μ := by
  let T : Plane →L[ℝ] Plane := (Real.sqrt 2)⁻¹ • ContinuousLinearMap.id ℝ Plane
  change μ = (μ ∗ μ).map T
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have z (K : StrongDual ℝ Plane) : (∫ x, K x ∂μ) = 0 := by
    exact (K.integral_comp_comm h).trans ((congrArg K m).trans (map_zero K))
  have eq : L.comp T = (Real.sqrt 2)⁻¹ • L := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [T]
  rw [charFunDual_map, eq, charFunDual_conv, IsGaussian.charFunDual_eq,
    IsGaussian.charFunDual_eq, ← Complex.exp_add]
  simp only [integral_complex_ofReal, z, Complex.ofReal_zero, zero_mul]
  rw [ContinuousLinearMap.coe_smul', variance_smul, inv_pow, Real.sq_sqrt (by norm_num)]
  push_cast
  congr 1
  ring

theorem centered_tail {L : Type*} [CompleteLattice L] {R : Rank L} (G : Geometry R)
    (A B : Flag R) (a : average A = 0) (b : average B = 0)
    (pair : IsGaussian (law G A B)) : TailReplication (law G A B) := by
  let μ := law G A B
  have f := (leftLp G A B).integrable (by norm_num)
  have g := (rightLp G A B).integrable (by norm_num)
  have x := (average_real A measurable_fst (leftLp G A B) (xmass G A B)).symm.trans a
  have y := (average_real B measurable_snd (rightLp G A B) (ymass G A B)).symm.trans b
  have zero : (∫ z, z ∂μ) = 0 := (integral_pair f g).trans (Prod.ext x y)
  haveI : IsGaussian μ := pair
  have d := centered_replication (μ := μ) (f.prodMk g) zero
  unfold Replicates Measure.conv at d
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at d
  intro p q
  have e := congrArg (fun ν : Measure Plane => ν (Set.Ici p ×ˢ Set.Ici q)) d
  dsimp only at e
  rw [Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)] at e
  exact e

variable {S : Rules} {X Y : ℕ → Flag (termRank S)} {A B : Flag (termRank S)}
local notation "G" => realized S

theorem CutsTo.replication (x : CutsTo X A) (y : CutsTo Y B)
    (u : UniformCuts X) (v : UniformCuts Y)
    (h : ∀ i, TailReplication (law (G) (X i) (Y i))) :
    TailReplication (law (G) A B) := by
  apply tailReplication_closed
  intro ε he
  obtain ⟨i,hi⟩ := (x.uniform_tails y u v he).exists
  exact ⟨_, inferInstanceAs (IsProbabilityMeasure (law (G) (X i) (Y i))), h i, hi⟩

theorem CutsTo.gaussian (x : CutsTo X A) (y : CutsTo Y B)
    (u : UniformCuts X) (v : UniformCuts Y)
    (a : ∀ i, average (X i) = 0) (b : ∀ i, average (Y i) = 0)
    (h : ∀ i, IsGaussian (law (G) (X i) (Y i))) :
    IsGaussian (law (G) A B) :=
  gaussianPair (x.replication y u v (fun i => centered_tail (G) _ _ (a i) (b i) (h i)))
    (leftLp _ _ _) (rightLp _ _ _)

private lemma unit_center {U : Flag (termRank S)} (h : Normal U 1) : average U = 0 := by
  rw [average_real U (μ := gaussianReal 0 1) measurable_id'
    (memLp_id_gaussianReal' 2 (by simp)) h, integral_id_gaussianReal]

theorem CutsTo.unitGaussian (x : CutsTo X A) (y : CutsTo Y B)
    (u : ∀ i, Normal (X i) 1) (v : ∀ i, Normal (Y i) 1)
    (c : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, sq (G) (X i) (X j) < ε)
    (d : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, sq (G) (Y i) (Y j) < ε)
    (h : ∀ i, IsGaussian (law (G) (X i) (Y i))) :
    IsGaussian (law (G) A B) :=
  x.gaussian y (unitCutCauchy u c) (unitCutCauchy v d)
    (fun i => unit_center (u i)) (fun i => unit_center (v i)) h

#print axioms centered_tail
#print axioms CutsTo.replication
#print axioms CutsTo.gaussian
#print axioms CutsTo.unitGaussian
end
end Graviterra.GridMetric
