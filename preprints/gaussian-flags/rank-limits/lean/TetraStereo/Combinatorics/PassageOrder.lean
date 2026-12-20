import TetraStereo.Combinatorics.PassageReadings

/-! # One-sided cut inequalities and a rigidity principle for sums

Two readings of equal mean coincide if strictly separated rational
thresholds cannot witness the first above the second. The estimates
do not assume a joint distribution for three or more readings.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication AlphabetPlacement
open scoped NNReal
noncomputable section

variable {L : Type*} [CompleteLattice L] {R : Rank L} (G : Geometry R) (A B : Flag R)

lemma deficit (p q : ℝ) :
    R.r (A.cut p) - R.r (A.cut p ⊓ B.cut q) =
      (law G A B).real {z | p ≤ z.1 ∧ z.2 < q} := by
  rw [xmass G A B,joint G A B,← measureReal_diff
    (show {z : Plane | p ≤ z.1 ∧ q ≤ z.2} ⊆ {z | p ≤ z.1} from fun _ e => e.1)
    (by measurability)]
  congr 1
  ext z
  simp only [Set.mem_diff, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨h.1, lt_of_not_ge fun k => h.2 ⟨h.1,k⟩⟩,
    fun h => ⟨h.1, fun k => h.2.not_ge k.2⟩⟩

lemma separated {p q : ℝ} (d : q < p) {U : L} (e : U ≤ A.cut p) :
    R.r U - R.r (U ⊓ B.cut q) ≤ sq G A B / (p-q)^2 := by
  have h : R.r U - R.r (U ⊓ B.cut q) ≤ R.r (A.cut p) - R.r (A.cut p ⊓ B.cut q) := by
    linarith only [R.mono (sup_le_sup (le_refl (B.cut q)) e), R.add (B.cut q) U,
      R.add (B.cut q) (A.cut p),congrArg R.r (inf_comm U (B.cut q)),
      congrArg R.r (inf_comm (A.cut p) (B.cut q))]
  rw [deficit G] at h
  have int : Integrable (fun z => (z.1-z.2)^2) (law G A B) :=
    ((leftLp G A B).sub (rightLp G A B)).integrable_sq
  have m := mul_meas_ge_le_integral_of_nonneg (μ := law G A B) (f := fun z => (z.1-z.2)^2)
    (Eventually.of_forall fun z => sq_nonneg (z.1-z.2)) int ((p-q)^2)
  have pos := sub_pos.mpr d
  refine h.trans ((measureReal_mono ?_).trans ((le_div_iff₀' (by positivity : 0 < (p-q)^2)).mpr m))
  intro z hz
  exact pow_le_pow_left₀ pos.le (sub_le_sub hz.1 hz.2.le) 2

include G in
theorem equal_of_order (e : average A = average B)
    (incl : ∀ p q : ℚ, q < p → A.cut p ≤ B.cut q) : A = B := by
  have h : ∀ᵐ z ∂law G A B, ∀ p q : ℚ, q < p → ¬ ((p:ℝ) ≤ z.1 ∧ z.2 < (q : ℝ)) := by
    simp only [ae_all_iff]
    intro p q hp
    rw [ae_iff]
    simp only [not_not]
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [← deficit G,inf_eq_left.mpr (incl p q hp),sub_self]
  have le : Prod.fst ≤ᵐ[law G A B] Prod.snd := by
    filter_upwards [h] with z hz
    by_contra! lt
    obtain ⟨p,a,b⟩ := exists_rat_btwn lt
    obtain ⟨q,c,d⟩ := exists_rat_btwn a
    exact hz p q (Rat.cast_lt.mp d) ⟨b.le,c⟩
  rw [average_real A measurable_fst (leftLp G A B) (xmass G A B),
    average_real B measurable_snd (rightLp G A B) (ymass G A B)] at e
  have eq := (integral_eq_iff_of_ae_le ((leftLp G A B).integrable (by norm_num))
    ((rightLp G A B).integrable (by norm_num)) le).mp e
  apply (sq_sep G A B).mp
  apply integral_eq_zero_of_ae
  filter_upwards [eq] with z hz
  simp [show z.1 = z.2 from hz]

#print axioms deficit
#print axioms separated
#print axioms equal_of_order
end
end Graviterra.Passage
