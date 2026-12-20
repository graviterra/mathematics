import TetraStereo.Combinatorics.ReplicationCuts

/-! # The two-copy equation is closed under uniform convergence of upper tails

Freeze either copy and the event for the other is an upper rectangle.
Replacing each copy in turn costs at most twice the original uniform
error. The proof does not require densities or nonsingular covariances.
-/
namespace Graviterra.Replication
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def doubleTail (a b : ℝ) : Set (Plane × Plane) := {z |
  a ≤ (Real.sqrt 2)⁻¹ * (z.1.1 + z.2.1) ∧
  b ≤ (Real.sqrt 2)⁻¹ * (z.1.2 + z.2.2)}

private lemma measurable_doubleTail (a b : ℝ) : MeasurableSet (doubleTail a b) := by
  unfold doubleTail
  measurability

private lemma slice (a b : ℝ) (x : Plane) :
    Prod.mk x ⁻¹' doubleTail a b =
      Ici (Real.sqrt 2 * a - x.1) ×ˢ Ici (Real.sqrt 2 * b - x.2) := by
  ext y
  simp only [mem_preimage, doubleTail, mem_setOf_eq, mem_prod, mem_Ici,
    le_inv_mul_iff₀ (by positivity : 0 < Real.sqrt 2), sub_le_iff_le_add']

variable {μ ν : Measure Plane} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma halfSwap (ρ : Measure Plane) [IsProbabilityMeasure ρ]
    {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ p q : ℝ, μ.real (Ici p ×ˢ Ici q) ≤ ν.real (Ici p ×ˢ Ici q) + ε)
    (a b : ℝ) :
    (ρ.prod μ).real (doubleTail a b) ≤ (ρ.prod ν).real (doubleTail a b) + ε := by
  have u : (ρ.prod μ) (doubleTail a b) ≤ (ρ.prod ν) (doubleTail a b) + ENNReal.ofReal ε := by
    rw [Measure.prod_apply (measurable_doubleTail a b),
      Measure.prod_apply (measurable_doubleTail a b)]
    calc
      _ ≤ ∫⁻ x, ν (Prod.mk x ⁻¹' doubleTail a b) + ENNReal.ofReal ε ∂ρ := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [slice]
        apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mp
        rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal he]
        exact h _ _
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have r := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mpr u
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal he] at r

private lemma swapTail (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b : ℝ) : (μ.prod ν).real (doubleTail a b) = (ν.prod μ).real (doubleTail a b) := by
  rw [measureReal_def, measureReal_def, ← Measure.prod_swap,
    Measure.map_apply measurable_swap (measurable_doubleTail a b)]
  have e : Prod.swap ⁻¹' doubleTail a b = doubleTail a b := by
    ext x
    simp [doubleTail, add_comm]
  rw [e]

theorem doubleTail_bound {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ p q : ℝ, μ.real (Ici p ×ˢ Ici q) ≤ ν.real (Ici p ×ˢ Ici q) + ε)
    (a b : ℝ) :
    (μ.prod μ).real (doubleTail a b) ≤ (ν.prod ν).real (doubleTail a b) + 2 * ε := by
  have v := halfSwap μ he h a b
  rw [swapTail μ ν a b] at v
  linarith only [v, halfSwap ν he h a b]

theorem tailReplication_closed
    (h : ∀ ε : ℝ, 0 < ε → ∃ ν : Measure Plane, IsProbabilityMeasure ν ∧
      TailReplication ν ∧
      ∀ p q : ℝ, |ν.real (Ici p ×ˢ Ici q) - μ.real (Ici p ×ˢ Ici q)| ≤ ε) :
    TailReplication μ := by
  intro a b
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real (Ici a ×ˢ Ici b) = (μ.prod μ).real (doubleTail a b)
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨ν,hν,t,e⟩ := h _ (div_pos pos (by norm_num : (0:ℝ) < 4))
  haveI := hν
  have r : ν.real (Ici a ×ˢ Ici b) = (ν.prod ν).real (doubleTail a b) :=
    congrArg ENNReal.toReal (t a b)
  have u := doubleTail_bound (μ := ν) (ν := μ) (div_nonneg pos.le (by norm_num : (0:ℝ) ≤ 4))
    (fun p q => by linarith only [(abs_le.mp (e p q)).2]) a b
  have v := doubleTail_bound (μ := μ) (ν := ν) (div_nonneg pos.le (by norm_num : (0:ℝ) ≤ 4))
    (fun p q => by linarith only [(abs_le.mp (e p q)).1]) a b
  rcases le_total (μ.real (Ici a ×ˢ Ici b)) ((μ.prod μ).real (doubleTail a b)) with w|w
  · have sign := abs_of_nonpos (sub_nonpos.mpr w)
    linarith only [pos, sign, r, u, v, (abs_le.mp (e a b)).2]
  · have sign := abs_of_nonneg (sub_nonneg.mpr w)
    linarith only [pos, sign, r, u, v, (abs_le.mp (e a b)).1]

#print axioms doubleTail_bound
#print axioms tailReplication_closed
end
end Graviterra.Replication
