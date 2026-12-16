import TetraStereo.Combinatorics.ShortExactTrioDescent

/-!
# A failure of descent forces a weak side of the doubled triangle

The three nonnegative coordinate sums total twice the prime. Each
is divisible by the prime. If all three were positive, they would
sum to at least three times the prime.
-/
namespace Zakharov.Transport.Trio
open Finset Specialize.Triple
variable {m p : ℕ} [Fact p.Prime] {B : Configuration (Fin m) 2}

def levels (B : Configuration (Fin m) 2) (k : Fin 3) (i : Fin m) : ℤ :=
  ![B i 0,B i 1,2 - B i 0 - B i 1] k

def side (B : Configuration (Fin m) 2) (k : Fin 3) : Finset (Fin m) :=
  univ.filter fun i => levels B k i = 0

theorem confines (ht : Family.Plane.Triangle (fun i => B i 0) (fun i => B i 1))
    (f : Fin p → Fin m) (hs : Silent (reduce p B) f) :
    ∃ k, ∀ i, f i ∈ side B k := by
  have pos : (0:ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let t (k) := ∑ i, levels B k (f i)
  have tot : t 0 + t 1 + t 2 = 2 * (p:ℤ) := by
    simp [t,levels,sum_sub_distrib]
    ring
  have nonneg (k : Fin 3) (i) : 0 ≤ levels B k (f i) := by
    have h := ht.1 (f i)
    dsimp only at h
    fin_cases k <;> simp [levels] <;> omega
  have div (j : Fin 2) : (p:ℤ) ∣ ∑ i, B (f i) j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [reduce,Int.cast_sum] using hs j
  have divs (k : Fin 3) : (p:ℤ) ∣ t k := by
    have a : (p:ℤ) ∣ t 0 := div 0
    have b : (p:ℤ) ∣ t 1 := div 1
    fin_cases k
    · exact a
    · exact b
    · have eq : t 2 = 2 * (p:ℤ) - (t 0 + t 1) := by omega
      exact eq.symm ▸ dvd_sub (dvd_mul_left _ _) (dvd_add a b)
  by_contra! hn
  have high (k : Fin 3) : (p:ℤ) ≤ t k := by
    apply Int.le_of_dvd _ (divs k)
    obtain ⟨i,hi⟩ := hn k
    have nz : levels B k (f i) ≠ 0 := by simpa [side] using hi
    exact sum_pos' (fun j _ => nonneg k j) ⟨i,mem_univ _,lt_of_le_of_ne (nonneg k i) nz.symm⟩
  have := high 0
  have := high 1
  have := high 2
  omega

theorem weak_side {K : Type} [Field K] [Algebra (ZMod p) K] [Finite K]
    (hp : 3 * 2 ^ m < p) (ht : Family.Plane.Triangle (fun i => B i 0) (fun i => B i 1))
    {X : Fin m → E K} (h : Readout p (point (reduce p B) X)) (gap : weak p 5 < m) :
    ∃ k, ¬ Strong (reduce p B) X (side B k) := by
  by_contra! hn
  obtain ⟨U,φ,hh⟩ := three_sets (by simpa using hp) h (side B) hn
    (fun f hs _ => confines ht f hs)
  exact gap.not_ge ((Short.wSizes_iff Fact.out).mp ⟨_,hh⟩)

assert_kernel_only confines
assert_kernel_only weak_side
#print axioms Zakharov.Transport.Trio.weak_side
end Zakharov.Transport.Trio
