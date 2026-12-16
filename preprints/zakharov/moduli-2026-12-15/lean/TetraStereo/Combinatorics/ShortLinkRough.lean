import TetraStereo.Combinatorics.ShortLinkLaw
import TetraStereo.Combinatorics.ShortLinkDivisor

/-!
# Composite moduli with large prime factors

Once the prime maxima stabilize, a single integral lattice maximizer
works simultaneously at every modulus whose prime factors are large
enough. The upper bound needs only one large prime divisor.
-/
namespace Zakharov.Link
open EmptySimplexPacking
variable {n d p : ℕ}

def Uniform (d : ℕ) : Prop :=
  ∃ B : ℕ, ∃ A : Configuration (Fin (L d)) d, UnitConfig A ∧
    ∀ n : ℕ, 1 < n → Rough B n → Hollow n (reduce n A) ∧ weak n d = L d

theorem uniform_iff : Uniform d ↔ Stabilizes d := by
  constructor
  · rintro ⟨B,A,_,h⟩
    refine ⟨B,fun p hp pr => (h p pr.one_lt ?_).2⟩
    intro q qr hd
    have eq := ((Nat.dvd_prime pr).mp hd).resolve_left qr.ne_one
    exact eq.symm ▸ hp
  · rintro ⟨C,hC⟩
    obtain ⟨A,hA⟩ := lAttained d
    obtain ⟨B,hB⟩ := unit_rough A hA
    refine ⟨max B C,A,hA,fun n hn hr => ?_⟩
    obtain ⟨p,pr,hp⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have pos : 0 < n := by omega
    have ha := hB n hn (fun q qr hq => (le_max_left _ _).trans (hr q qr hq))
    have high := hC p ((le_max_right _ _).trans (hr p pr hp)) pr
    exact ⟨ha,le_antisymm ((weak_divisor pos pr hp).trans high.le)
      (weak_lower pos pr hp ⟨_,ha⟩)⟩

theorem uniform_through_five (hd : d ≤ 5) : Uniform d :=
  uniform_iff.mpr (through_five d hd)

theorem composite_five :
    ∃ B : ℕ, ∃ A : Configuration (Fin (L 5)) 5, UnitConfig A ∧
      ∀ n : ℕ, 1 < n → (∀ q : ℕ, q.Prime → q ∣ n → B ≤ q) →
        Hollow n (reduce n A) ∧ weak n 5 = Geometric.polytopeMax 5 := by
  rw [Geometric.polytopeMax_eq]
  exact uniform_through_five le_rfl

theorem one_factor (hn : 0 < n) (pr : p.Prime) (hd : p ∣ n) (hp : 2^1048576 < p) :
    weak n 5 ≤ L 5 + 5 := by
  letI : Fact p.Prime := ⟨pr⟩
  exact (weak_divisor hn pr hd).trans (Last.distance_five hp).1

theorem odd_if_42 (h : L 5 = 42) :
    ∃ B : ℕ, ∀ n : ℕ, 1 < n → Odd n →
      (∃ p ≥ B, p.Prime ∧ p ∣ n) → weak n 5 = 42 := by
  obtain ⟨B,hB⟩ := stable_five
  refine ⟨B,fun n hn ho => ?_⟩
  rintro ⟨p,hp,pr,hd⟩
  have pos : 0 < n := by omega
  apply le_antisymm ((weak_divisor pos pr hd).trans ((hB p hp pr).trans h).le)
  exact weak_lower pos pr hd (Edel.Modular.labels (by obtain ⟨k,hk⟩ := ho; omega))

assert_kernel_only uniform_iff
assert_kernel_only uniform_through_five
assert_kernel_only composite_five
assert_kernel_only one_factor
assert_kernel_only odd_if_42
#print axioms Zakharov.Link.composite_five
end Zakharov.Link
