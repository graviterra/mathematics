import TetraStereo.Combinatorics.TwoSite

/-! # A third nontrivial lattice support

At most 32 maximal supports each contribute a first label. If all but
two supports are singletons, at most 2 × 35 further labels occur.
This count uses no disjointness assumptions on the supports.
-/

namespace Zakharov.Lattice

open Finset Family EmptySimplexPacking
open scoped Classical

variable {n : ℕ} {b : Fin 5 → Row (Fin n)}

theorem cubic_third_of_103 (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hn : 103 ≤ n) (F G : Finset (Fin n)) :
    ∃ H s, Site b H s ∧ F ≠ H ∧ G ≠ H := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨N,hN⟩ := eventual_reduction hu
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes N
  letI := Fact.mk pr
  have hv := hN p hp pr
  by_contra bad
  have cover : (univ : Finset (Fin n)) ⊆ (peaks b).biUnion id := by
    intro i _
    exact mem_biUnion.mpr (label_peak b i)
  have bound (I : Finset (Fin n)) (hi : I ∈ peaks b) :
      I.card ≤ 1 + (if I = F then 35 else 0) + (if I = G then 35 else 0) := by
    have h := mem_peaks.mp hi
    obtain ⟨s,hs⟩ := h.1
    obtain ⟨r,hr⟩ := project ho hs hv
    have small : I.card ≤ 36 := by simpa using small_cap hr le_rfl
    by_cases f : I = F
    · rw [if_pos f]
      omega
    by_cases g : I = G
    · rw [if_pos g]
      omega
    have le : I.card ≤ 1 :=
      le_of_not_gt (fun a => bad ⟨I,s,full_site h hs a,Ne.symm f,Ne.symm g⟩)
    omega
  have size : n ≤ ∑ I ∈ peaks b, (1 + (if I = F then 35 else 0) +
      (if I = G then 35 else 0)) := calc
    _ = (univ : Finset (Fin n)).card := by simp
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ I ∈ peaks b, I.card := card_biUnion_le
    _ ≤ _ := sum_le_sum bound
  have le : (peaks b).card ≤ 32 := peak_bound b
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_ite_eq'] at size
  split_ifs at size <;> omega

theorem cubic_third (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n) (F G : Finset (Fin n)) :
    ∃ H s, Site b H s ∧ F ≠ H ∧ G ≠ H :=
  cubic_third_of_103 ho hu (by omega) F G

assert_kernel_only cubic_third_of_103
assert_kernel_only cubic_third
#print axioms Zakharov.Lattice.cubic_third

end Zakharov.Lattice
