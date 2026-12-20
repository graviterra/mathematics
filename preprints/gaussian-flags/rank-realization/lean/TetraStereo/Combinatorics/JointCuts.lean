import TetraStereo.Combinatorics.CutCompact

/-! Realize the two-flag law from the marginal laws and rational rank
geometry. No simultaneous classical coupling of three flags is needed. -/
namespace Graviterra.CutLaw
open MeasureTheory Set Replication
noncomputable section
variable {L : Type*} [Lattice L] [OrderTop L] (R : Rank L)
    {α β : Measure ℝ} [IsProbabilityMeasure α] [IsProbabilityMeasure β]

def read (x : Board) : Plane := (decode x.1,decode x.2)
lemma read_meas : Measurable read :=
  (measurable_decode.comp measurable_fst).prodMk (measurable_decode.comp measurable_snd)

theorem joint (rt : R.r ⊤ = 1) {X Y : ℚ → L} (hx : Antitone X) (hy : Antitone Y)
    (mx : ∀ p : ℚ, R.r (X p) = α.real (Ici (p:ℝ)))
    (my : ∀ p : ℚ, R.r (Y p) = β.real (Ici (p:ℝ))) :
    ∃ μ : Measure Plane, IsProbabilityMeasure μ ∧ μ.map Prod.fst = α ∧ μ.map Prod.snd = β ∧
      ∀ p q : ℚ, μ.real {z | p ≤ z.1 ∧ q ≤ z.2} = R.r (X p ⊓ Y q) := by
  obtain ⟨ν,pν,s,t,e⟩ := couple R X Y rt hx hy
  letI : IsProbabilityMeasure (ν.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : IsProbabilityMeasure (ν.map Prod.snd) := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have a (p : ℚ) : (ν.map Prod.fst).real (hit p) = α.real (Ici (p:ℝ)) := by
    rw [map_measureReal_apply measurable_fst (measurable_hit _),← mx,← s]
    congr 1; ext; simp
  have b (q : ℚ) : (ν.map Prod.snd).real (hit q) = β.real (Ici (q:ℝ)) := by
    rw [map_measureReal_apply measurable_snd (measurable_hit _),← my,← t]
    congr 1; ext; simp

  refine ⟨ν.map read, Measure.isProbabilityMeasure_map read_meas.aemeasurable,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst read_meas]
    exact (Measure.map_map measurable_decode measurable_fst).symm.trans (map_decode a)
  · rw [Measure.map_map measurable_snd read_meas]
    exact (Measure.map_map measurable_decode measurable_snd).symm.trans (map_decode b)
  · intro p q
    rw [map_measureReal_apply read_meas (by measurability),← e]
    apply measureReal_congr
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (ae_encode_decode a),
      ae_of_ae_map measurable_snd.aemeasurable (ae_encode_decode b)] with z hz ht
    change ((p:ℝ) ≤ decode z.1 ∧ (q:ℝ) ≤ decode z.2) = (z.1 ∈ hit p ∧ z.2 ∈ hit q)
    conv => rhs; rw [← hz, ← ht]
    simp [encode,hit]

#print axioms joint
end
end Graviterra.CutLaw
