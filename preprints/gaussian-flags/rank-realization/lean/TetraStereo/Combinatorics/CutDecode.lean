import TetraStereo.Combinatorics.CutSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Decode one marginal from rational upper tails. Rational closed cuts
of real numbers form a Borel subset of all antitone Boolean sequences.
The marginal equations put full mass on this subset, even when the real
law has atoms at rational points. -/
namespace Graviterra.CutLaw
open MeasureTheory Set MeasurableSpace
noncomputable section

/-- The coding uses closed lower sets, including their rational endpoints. -/
def encode (x : ℝ) : Cuts := by
  refine ⟨fun p => decide ((p:ℝ) ≤ x),?_⟩
  intro p q hpq
  by_cases h : (q:ℝ) ≤ x
  · have k : (p:ℝ) ≤ x := (by exact_mod_cast hpq : (p:ℝ) ≤ q).trans h
    simp [h,k]
  · simp [h]

theorem encode_hit (p : ℚ) : encode ⁻¹' hit p = Ici (p:ℝ) := by
  ext x
  simp [hit,encode]

theorem measurable_encode : Measurable encode := by
  apply Measurable.subtype_mk
  refine measurable_pi_iff.mpr fun p => measurable_to_bool ?_
  change MeasurableSet (encode ⁻¹' hit p)
  rw [encode_hit]
  exact measurableSet_Ici

theorem encode_injective : Function.Injective encode := by
  have le {x y : ℝ} (e : encode x = encode y) : x ≤ y := by
    by_contra! h
    obtain ⟨p,a,b⟩ := exists_rat_btwn h
    have q : x ∈ encode ⁻¹' hit p := by rw [encode_hit]; exact b.le
    have r : y ∈ encode ⁻¹' hit p := by rw [mem_preimage,← e]; exact q
    rw [encode_hit] at r
    exact a.not_ge r
  exact fun _ _ e => le_antisymm (le e) (le e.symm)

theorem encodeEmbedding : MeasurableEmbedding encode :=
  measurable_encode.measurableEmbedding encode_injective

def decode : Cuts → ℝ := encodeEmbedding.invFun

theorem measurable_decode : Measurable decode := encodeEmbedding.measurable_invFun

@[simp] theorem decode_encode (x : ℝ) : decode (encode x) = x :=
  encodeEmbedding.leftInverse_invFun x

theorem generate_hits : (inferInstance : MeasurableSpace Cuts) = generateFrom (range hit) := by
  apply le_antisymm
  · letI : MeasurableSpace Cuts := generateFrom (range hit)
    have hv : Measurable (fun x : Cuts => x.val) := by
      refine measurable_pi_iff.mpr fun p => measurable_to_bool ?_
      exact measurableSet_generateFrom (mem_range_self p)
    intro s hs
    obtain ⟨u,hu,rfl⟩ := hs
    exact hv hu
  · refine generateFrom_le ?_
    rintro _ ⟨p,rfl⟩
    exact measurable_hit p

theorem pi_hits : IsPiSystem (range hit) := by
  have anti : Antitone hit := by
    intro p q hpq x hx
    have h := x.property hpq
    change x.val q = true at hx
    change x.val p = true
    rw [hx] at h
    exact le_antisymm le_top h
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ _
  rcases le_total p q with e|e
  · exact ⟨q,(inter_eq_right.mpr (anti e)).symm⟩
  · exact ⟨p,(inter_eq_left.mpr (anti e)).symm⟩

variable {ν : Measure Cuts} {μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

/-- Equality on the hit cylinders determines the entire cut marginal. -/
theorem eq_map_encode (h : ∀ p : ℚ, ν.real (hit p) = μ.real (Ici (p:ℝ))) :
    ν = μ.map encode := by
  refine ext_of_generate_finite _ generate_hits pi_hits ?_ ?_
  · rintro _ ⟨p,rfl⟩
    rw [Measure.map_apply measurable_encode (measurable_hit p),encode_hit]
    exact (measureReal_eq_measureReal_iff).mp (h p)
  · rw [Measure.map_apply measurable_encode MeasurableSet.univ,preimage_univ,
      measure_univ,measure_univ]

theorem map_decode (h : ∀ p : ℚ, ν.real (hit p) = μ.real (Ici (p:ℝ))) :
    ν.map decode = μ := by
  rw [eq_map_encode h,Measure.map_map measurable_decode measurable_encode,
    show decode ∘ encode = id by funext x; exact decode_encode x,Measure.map_id]

/-- One common full-measure event works for all rational queries. -/
theorem ae_encode_decode (h : ∀ p : ℚ, ν.real (hit p) = μ.real (Ici (p:ℝ))) :
    ∀ᵐ x ∂ν, encode (decode x) = x := by
  rw [eq_map_encode h]
  filter_upwards [ae_map_mem_range encode encodeEmbedding.measurableSet_range μ] with x hx
  obtain ⟨r,rfl⟩ := hx
  rw [decode_encode]

theorem decode_hit (h : ∀ p : ℚ, ν.real (hit p) = μ.real (Ici (p:ℝ))) (p : ℚ) :
    (decode ⁻¹' Ici (p:ℝ)) =ᵐ[ν] hit p := by
  rw [← encode_hit]
  filter_upwards [ae_encode_decode h] with x hx
  change (encode (decode x) ∈ hit p) = (x ∈ hit p)
  rw [hx]

#print axioms encodeEmbedding
#print axioms eq_map_encode
#print axioms map_decode
#print axioms ae_encode_decode
#print axioms decode_hit
end
end Graviterra.CutLaw
