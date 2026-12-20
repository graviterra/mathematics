import TetraStereo.Combinatorics.SeedFunding

/-! A numerical grid budget derived for the actual finite terms. -/
namespace Graviterra.Seed
open RankForcing SignedOrbit SignedSelection CopyGrid Harmonic MeasureTheory Set
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m q : ℕ}

lemma inner (hq : 0 < q) (p : ℚ) :
    {x | x ∈ upper q ((p:ℝ)+q/(m:ℝ)) ∧ ∀ j, (x j)^2 < (m:ℝ)^2} ⊆
      event m Finset.univ (Real.sqrt q * p) := by
  rintro x ⟨a,u⟩
  refine ⟨fun j _ => ?_,?_⟩
  · have h := u j
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]
  change (p:ℝ) + q/(m:ℝ) ≤ score (equal q) x at a
  simp only [score,equal,← Finset.mul_sum] at a
  have sq : 1 ≤ Real.sqrt q := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ q by exact_mod_cast hq)
  rw [le_inv_mul_iff₀ (by linarith : 0 < Real.sqrt q),mul_add] at a
  rw [Finset.card_univ,Fintype.card_fin]
  exact (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) sq)).trans a

theorem error {R : ℕ → Rules} {X : Fin q → Axis Label}
    (h : Moments μ 1) (hq : 0 < q) (hm : 0 < m) (p : ℚ)
    (H : ∀ i, Axes (R i) (rowLaw μ i) X) :
    upTo (fun i => (m:ℝ)^2 * ((ensemble μ i q).real (upper q p) -
      (R i).r (grid m (List.ofFn X) p))) ((q:ℝ)*(1+(m:ℝ))) := by
  apply miss h hq hm
  intro i
  have f := fund (H i) hm (List.ofFn (id : Fin q → Fin q))
    (List.nodup_ofFn.mpr Function.injective_id) 0 p q
  have e : (List.ofFn (id : Fin q → Fin q)).toFinset = Finset.univ := by
    ext j
    simp [List.mem_ofFn]
  rw [e,Rat.cast_zero,sub_zero,List.map_ofFn,Function.comp_id] at f
  rw [grid,List.length_ofFn]
  exact (measureReal_mono (μ := ensemble μ i q) (inner hq p)).trans f

#print axioms inner
#print axioms error
end
end Graviterra.Seed
