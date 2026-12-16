import TetraStereo.Combinatorics.ShortLinkSix
import TetraStereo.Combinatorics.ShortLinkExtreme

/-!
# Exact classification at every positive modulus for six points

A zero sum may wrap around the modulus. For odd length the only
nonconstant case is an exact zero in the first four coordinates.
The common last coordinate always sums to the modulus.
-/
namespace Zakharov.Link
open Finset EmptySimplexPacking

theorem odd_iff {n : ℕ} (ho : Odd n) :
    Hollow n (reduce n points) ↔ ¬ Hit n := by
  have hn : 0 < n := by obtain ⟨k,hk⟩ := ho; omega
  refine ⟨fun h e => fail_hit hn e h, fun miss => (counts_iff hn _).mpr ?_⟩
  intro w h z
  have e := (zero_iff w).mp z
  simp only [sums] at e
  have t := (total w).symm.trans h
  rcases extreme ho t (e 0) (e 1) (e 2) (e 3) with one|⟨a,b,c,d⟩
  · rcases one with r|r|r|r|r|r
    · exact ⟨0,r⟩
    · exact ⟨1,r⟩
    · exact ⟨2,r⟩
    · exact ⟨3,r⟩
    · exact ⟨4,r⟩
    · exact ⟨5,r⟩
  · exact (miss (mass t a b c d)).elim

theorem classification {n : ℕ} (hn : 0 < n) :
    Hollow n (reduce n points) ↔ Odd n ∧ n / 9 < n % 9 := by
  rcases Nat.even_or_odd n with he|ho
  · exact iff_of_false (fail_even hn he) (by
      rintro ⟨⟨k,hk⟩,_⟩
      obtain ⟨l,hl⟩ := he
      omega)
  · rw [odd_iff ho,hit_iff,not_le,and_iff_right ho]

theorem last_success :
    Hollow 71 (reduce 71 points) ∧ ∀ n ≥ 72, ¬ Hollow n (reduce n points) := by
  refine ⟨(odd_iff (show Odd 71 from ⟨35,rfl⟩)).mpr miss, fun n hn => ?_⟩
  exact fail_hit (by omega) (hits n hn)

theorem not_unit : ¬ UnitConfig points := by
  intro h
  obtain ⟨M,hM⟩ := eventual_reduction h
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max M 72)
  exact last_success.2 p (by omega) (hM p (by omega) pr)

assert_kernel_only odd_iff
assert_kernel_only classification
assert_kernel_only last_success
assert_kernel_only not_unit
#print axioms Zakharov.Link.classification
end Zakharov.Link
