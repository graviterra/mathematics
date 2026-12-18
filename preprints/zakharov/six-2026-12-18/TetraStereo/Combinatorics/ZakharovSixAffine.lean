import TetraStereo.Combinatorics.ZakharovSixSpan

/-!
# Testing the affine span by constant readings

The image of the zero-mass subspace is the direction space of the
projected labels. A proper direction space has a nonzero annihilator.
-/

namespace Zakharov.Six

variable {n h : ℕ} {X : Fin n → Fin h → ℚ}

theorem spans_of_no_const (hn : 0 < n)
    (h : ∀ (a : Module.Dual ℚ (Fin h → ℚ)) (v : ℚ), (∀ i, a (X i) = v) → a = 0) :
    Spans X := by
  let mass := combine (fun _ : Fin n => (1 : ℚ))
  let D := (LinearMap.ker mass).map (combine X)
  intro x
  have hx : x ∈ D := by
    by_contra miss
    obtain ⟨a, hnz, hker⟩ := Submodule.exists_le_ker_of_notMem miss
    let k : Fin n := ⟨0, hn⟩
    have hc (i) : a (X i) = a (X k) := by
      rw [← sub_eq_zero, ← map_sub]
      apply LinearMap.mem_ker.mp
      apply hker
      refine ⟨Pi.single i 1 - Pi.single k 1, ?_, ?_⟩
      · apply LinearMap.mem_ker.mpr
        rw [map_sub]
        simp only [mass, combine_single, sub_self]
      · rw [map_sub, combine_single, combine_single]
    exact hnz (by rw [h a _ hc, LinearMap.zero_apply])
  obtain ⟨e, he, hy⟩ := hx
  refine ⟨e, ?_, ?_⟩
  · simpa [LinearMap.mem_ker, mass, combine_apply] using he
  · rw [weight_eq_sum]
    exact hy

theorem Spans.no_const (hs : Spans X) (a : Module.Dual ℚ (Fin h → ℚ)) (v : ℚ)
    (hc : ∀ i, a (X i) = v) : a = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨e, he, rfl⟩ := hs x
  simp only [weight_eq_sum, map_sum, map_smul, hc, ← Finset.sum_smul,
    he, zero_smul, LinearMap.zero_apply]

end Zakharov.Six

assert_kernel_only Zakharov.Six.spans_of_no_const
assert_kernel_only Zakharov.Six.Spans.no_const
