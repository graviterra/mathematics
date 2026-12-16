import TetraStereo.Combinatorics.ShortLastRelations
import TetraStereo.Combinatorics.ShortLastFour

/-!
# A common triple for the short readings of a nine at a single prime

Every hollow nine in dimension three admits a two-row bounded frame.
Transferring all small affine readings into one integral model allows
the same three labels to control their integer sums simultaneously.
-/

namespace Zakharov.Last
open Short EmptySimplexPacking

variable {p : ℕ} [Fact p.Prime]

theorem nine_frame (hp : 2^1048576 < p) {X : Fin 9 → Fin 3 → ZMod p}
    (hX : Hollow p X) : HasFrame X := by
  obtain ⟨t,ht,A,h⟩ := prime_root (d:=2) (by decide) (by decide) hp hX
  by_cases hle : t ≤ 1
  · have le := small_line_prime hp hX h.1 h.2.1 h.2.2 hle
    rw [two] at le
    exact absurd le (by decide)
  · exact h.frameP (by decide) hp ht (by omega)

/-- The choice of labels depends only on X. -/
theorem nine_prime_rows (hp : 2^1048576 < p) {X : Fin 9 → Fin 3 → ZMod p}
    (hX : Hollow p X) :
    ∃ a b c : Fin 9, ∀ r : Row (Fin 9), affine X r → (∀ i, (r i).natAbs ≤ 2^2685) →
      ∑ i, r i = 3 * (r a + r b + r c) := by
  obtain ⟨A,ho,hi,hf,hb⟩ := nine_frame hp hX
  obtain ⟨Y,_,hu,_,hrows,_⟩ := compress_prime_data (d:=2) (by decide)
    (by simp) hp hX A ho hi hf hb
  obtain ⟨f,hf'⟩ := family_of_integral hu
  obtain ⟨a,b,c,he⟩ := nine_rows Slice.Spatial.Grid.solid f
  exact ⟨a,b,c,fun r hr hb' => he r (hf' r (hrows r hr hb'))⟩

theorem nine_prime (hp : 2^1048576 < p) {X : Fin 9 → Fin 3 → ZMod p}
    (hX : Hollow p X) (r : Row (Fin 9)) (hr : affine X r)
    (hb : ∀ i, (r i).natAbs ≤ 2^2685) : (3:ℤ) ∣ ∑ i, r i := by
  obtain ⟨a,b,c,he⟩ := nine_prime_rows hp hX
  exact ⟨_,he r hr hb⟩

assert_kernel_only nine_frame
assert_kernel_only nine_prime_rows
assert_kernel_only nine_prime
#print axioms Zakharov.Last.nine_prime

end Zakharov.Last
