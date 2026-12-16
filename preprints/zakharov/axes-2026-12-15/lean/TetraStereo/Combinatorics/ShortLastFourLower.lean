import TetraStereo.Combinatorics.ShortLastThree
import TetraStereo.Combinatorics.SmallTwenty

/-! # Dimension four admits a bounded lattice maximizer -/
namespace Zakharov.Last
open Short FiveThreshold

theorem four_model : ∃ Y : Configuration (Fin (L 4)) 4, small Y ∧ UnitConfig Y := by
  have lo := twenty
  have hn : L 4 ≤ 126 := lattice_caps.2.trans (by decide)
  letI : Nontrivial (Fin (L 4)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨X,hX⟩ := lAttained 4
  obtain ⟨_,_,_,h⟩ := rational_root hn hX
  have ht := small_root lo hX h.1 h.2.1 h.2.2
  exact compress_rational (d:=3) (by decide) (by simpa) hX (h.frameQ (by decide) ht)

theorem four_lower {p : ℕ} [Fact p.Prime] (hp : 2^1048576 < p) : L 4 ≤ weak p 4 := by
  obtain ⟨X,hs,hX⟩ := four_model
  exact (wSizes_iff Fact.out).mp ⟨_,hs.reduce hX (by decide) hp⟩

/-- Compress a four-dimensional maximizer and take its product with a binary axis. -/
theorem five_lower {p : ℕ} [Fact p.Prime] (hp : 2^1048576 < p) :
    max 42 (2 * L 4) ≤ weak p 5 :=
  max_le ((Edel.Modular.prime_bound Fact.out).mpr (large hp))
    ((Nat.mul_le_mul_left 2 (four_lower hp)).trans (double_weak 4))

assert_kernel_only four_model
assert_kernel_only four_lower
assert_kernel_only five_lower
end Zakharov.Last
