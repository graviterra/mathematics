import TetraStereo.Combinatorics.GeoProjectRank
import TetraStereo.Combinatorics.GeoSmallTetra

/-! # Twenty-one labels in dimension four force a full base -/
namespace Zakharov
open Family

theorem four21 (h : SolidClassification) (g : Family 4 21) (k : ℕ) (B : Base g k) :
    k = 4 := by
  rcases four21_cases h g k B with hk|⟨D,hD⟩
  · exact hk
  · exact (small_tetra h D hD).elim

theorem Family.Base.level21 {n : ℕ} {f : Family 5 n} (B : Base f 3)
    (models : SolidClassification) {I : Support (Fin n)} {v : Row (Fin n)} (hv : f.Global v)
    {c : ℤ} (flat : ∀ i, I i → v i = c) (away : ∃ i, v i ≠ c) (size : mass I = 21) :
    f.TwoGain B.b I := by
  obtain ⟨g,he⟩ := cut_at hv flat away (by omega)
  obtain ⟨k,⟨D⟩⟩ := g.integral_base ⟨0,by omega⟩
  refine rank_cut_two D he (B.span_total hv) flat away ?_
  have eq : k = 4 := by
    revert D
    clear he
    revert g
    rw [size]
    exact fun G => four21 models G k
  omega

assert_kernel_only four21
assert_kernel_only Family.Base.level21
end Zakharov
