import TetraStereo.Combinatorics.ZakharovSixCorrection

/-!
# Comparison and affine-row formulations

The local test is equivalent to separation by rational-valued affine
readings on the actual positive support of each comparison.
-/

noncomputable section
namespace Zakharov.Six
variable {ι H P : Type} [Fintype ι] {K : Type*} [Field K] [CharZero K]
variable {X : ι → P → ℚ} {Y : ι → H → K}

theorem Local.admissible (h : Local X Y) : Admissible X Y := by
  classical
  intro w
  by_cases hw : weight X (delta w) = 0
  · obtain ⟨g, hg, hn⟩ := h w hw
    have hh (d) (hd : OnBase X (used w) d) : ∃ q : ℚ, combine (g ∘ Y) d = (q : K) := by
      obtain ⟨q, hq⟩ := hg d hd
      refine ⟨q, ?_⟩
      change (g.restrictScalars ℚ) (weight Y d) = (q : K) at hq
      simpa only [combine_apply, weight_eq_sum, map_sum, map_smul,
        LinearMap.restrictScalars_apply, Function.comp_apply] using hq
    obtain ⟨C, hc⟩ := correction hh
    have use (i : ι) : ∃ q : ℚ, i ∈ used w → g (Y i) - C (1, X i) = (q : K) := by
      by_cases hi : i ∈ used w
      · obtain ⟨q, hq⟩ := hc i hi
        exact ⟨q, fun _ => hq⟩
      exact ⟨0, fun h' => (hi h').elim⟩
    choose r hr using use
    let a := -(C.comp (LinearMap.inr ℚ ℚ (P → ℚ)))
    have he (i) (hi : i ∈ used w) : (r i : K) = -C (1,0) + a (X i) + g (Y i) := by
      have eq : C (1, X i) = C (1,0) + C (0,X i) := by rw [← map_add]; simp
      rw [← hr i hi, eq]
      change _ = -C (1,0) + -C (0,X i) + _
      ring
    refine ⟨r, _, a, g, he, fun hz => hn ?_⟩
    rw [eval_affine he (delta_base w X hw), hz, Rat.cast_zero]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    refine ⟨fun i => X i j, 0, (Algebra.linearMap ℚ K).comp (LinearMap.proj j),
      0, fun i _ => by simp, ?_⟩
    simpa [weight] using hj

theorem admissible_iff_local : Admissible X Y ↔ Local X Y :=
  ⟨Admissible.localTest, Local.admissible⟩

end Zakharov.Six
