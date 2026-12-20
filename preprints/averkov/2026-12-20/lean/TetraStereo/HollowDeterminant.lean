import TetraStereo.HollowEnvelope
import TetraStereo.HollowDetBudget
import TetraStereo.HollowFacetPyramid

/-! A measure bound with a determinant correction. Only one point of
the entire polytope must be strictly past the first n thresholds. -/
noncomputable section
namespace Hollow.Simplex
open Set MeasureTheory
variable {n u : ℕ} {L : Vec (n+1)} {b : ℕ → ℝ}
variable {P : Set (Vec (n+1))} {m : ℝ}

theorem Frame.corrected (e : Frame u L b) (hx : Shadow u P)
    (sub : P ⊆ region L 1) (hm : 0 < m)
    (gap : (Bary.tail b n - u / L 0) / (u / L 0) ≤ Real.log m) :
    (∏ i, L i) ≤ m * ((f u n : ℝ)^2 / u) ∧
    ((∏ i, L i) = m * ((f u n : ℝ)^2 / u) → m = 1 ∧ L = axes u n) := by
  have hu : (0 : ℝ) < u := by exact_mod_cast e.grid
  have hp := div_pos hu (e.pos 0)
  have last : n = 0 ∨ (u : ℝ)/L 0 ≤ b (n-1) := by
    by_cases h : n = 0
    · exact Or.inl h
    right
    let i : Fin n := ⟨n-1,by omega⟩
    change (u : ℝ)/L 0 ≤ b i
    rw [e.ratio i]
    exact div_le_div_of_nonneg_left hu.le (e.pos _) (e.last i)
  obtain ⟨bound,pin⟩ := Bary.det_budget_log (e.admissible hx sub) hp last hm gap
  have fp : (0 : ℝ) < f u n := by exact_mod_cast f_positive e.grid n
  have pp : 0 < ∏ i, L i := Finset.prod_pos fun i _ => e.pos i
  rw [mul_assoc,e.product_eq] at bound
  unfold Bary.residual at bound
  constructor
  · field_simp at bound ⊢
    linarith
  intro eq
  have mass : Bary.residual u n ^ 2 = m * Bary.prod u b n * ((u : ℝ)/L 0) := by
    rw [mul_assoc,e.product_eq,eq]
    unfold Bary.residual
    field_simp
  obtain ⟨one,xt,tr,entries⟩ := pin mass
  refine ⟨one,?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have tail : (u : ℝ)/L 0 = (u : ℝ)/f u n := xt.trans tr
    simp only [axes, Fin.cons_zero]
    exact mul_left_cancel₀ hu.ne' ((div_eq_div_iff (e.pos 0).ne' fp.ne').mp tail).symm
  · have hh := entries j j.isLt
    change b j = (u : ℝ)/((f u j : ℝ)+1) at hh
    rw [e.ratio j] at hh
    simp only [axes,Fin.cons_succ,Shear.L,Nat.cast_add,Nat.cast_one]
    exact mul_left_cancel₀ hu.ne' ((div_eq_div_iff (e.pos j.succ).ne' (by positivity)).mp hh).symm


theorem Frame.sharp (e : Frame u L b) (hx : Shadow u P)
    (sub : P ⊆ region L 1) (hm : 0 < m)
    (gap : (Bary.tail b n - u / L 0) / (u / L 0) ≤ Real.log m) :
    (n+1).factorial * (volume P).toReal ≤ m * ((f u n : ℝ)^2 / u) ∧
    ((n+1).factorial * (volume P).toReal = m * ((f u n : ℝ)^2 / u) →
      m = 1 ∧ P = exampleBody u n) := by
  obtain ⟨lim,rigid⟩ := e.corrected hx sub hm gap
  have hv := volume_region _ e.pos 1 zero_le_one
  rw [one_pow,one_mul] at hv
  have pn : 0 < ((n+1).factorial : ℝ) := by positivity
  have mid : (n+1).factorial * (volume P).toReal ≤ ∏ i, L i := by
    have hm := measure_mono (μ := volume) sub
    rw [hv] at hm
    have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (div_nonneg (Finset.prod_nonneg (fun i _ => (e.pos i).le))
        pn.le)] at hs
    rwa [mul_comm,← le_div_iff₀ pn]
  refine ⟨mid.trans lim, fun eq => ?_⟩
  obtain ⟨one,axis⟩ := rigid (le_antisymm lim (eq.ge.trans mid))
  refine ⟨one,?_⟩
  have inEx : P ⊆ exampleBody u n := by rw [axis] at sub; exact sub
  obtain ⟨ex,_,vx⟩ := attainment e.grid n
  have fin := ex.1.compact.measure_lt_top (μ := volume)
  have same : volume P = volume (exampleBody u n) := by
    apply (ENNReal.toReal_eq_toReal_iff' (lt_of_le_of_lt (measure_mono inEx) fin).ne fin.ne).mp
    rw [vx,ENNReal.toReal_ofReal (by positivity)]
    rw [one,one_mul,mul_comm] at eq
    exact (eq_div_iff pn.ne').mpr eq
  have hp := hx.1.compact.isClosed
  refine Subset.antisymm inEx (Facet.closed_full (μ := volume) ex.1.convex ex.2.1 hp ?_)
  rw [ae_restrict_iff' ex.1.compact.measurableSet]
  exact (ae_eq_of_subset_of_measure_ge inEx same.ge hp.measurableSet.nullMeasurableSet
    fin.ne).symm.le

end Hollow.Simplex

assert_kernel_only Hollow.Simplex.Frame.corrected
assert_kernel_only Hollow.Simplex.Frame.sharp
#print axioms Hollow.Simplex.Frame.sharp
