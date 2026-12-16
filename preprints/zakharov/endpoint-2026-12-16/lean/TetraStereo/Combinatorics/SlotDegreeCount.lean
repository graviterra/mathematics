import TetraStereo.Combinatorics.SlotDegree

/-! # Nine nontrivial supports from parity and incidence bounds

Let P count nontrivial maximal supports. Every support contributes at most
36 incidences. A color costs the nonnegative part of 7 times its size minus
twice its total degree. A free singleton might cost 7, but every singleton
reserved by a support lies on it and so costs at most 5. Thus each support
saves a full 12 across its reserved colors, and 7n ≤ 384 + 60P.
-/

namespace Zakharov.Lattice

open Finset Family EmptySimplexPacking
open scoped Classical

variable {n : ℕ} {b : Fin 5 → Row (Fin n)}

theorem sum_vertexColor_card (b : Fin 5 → Row (Fin n)) :
    ∑ c, (vertexColor b c).card = n := by
  simpa [vertexColor] using
    (sum_fiberwise univ (fun i => parity (fun j => b j i)) (fun _ => (1 : ℕ)))

theorem sum_massAt (b : Fin 5 → Row (Fin n)) :
    ∑ c, massAt b c = ∑ F ∈ nontrivialPeaks b, F.card := calc
  _ = ∑ i, degree b i :=
    sum_fiberwise univ (fun i => parity (fun j => b j i)) (degree b)
  _ = ∑ i : Fin n, ∑ F ∈ nontrivialPeaks b, if i ∈ F then 1 else 0 := by
    simp only [degree,incident,sum_boole,Nat.cast_id]
  _ = _ := by rw [sum_comm]; simp

theorem total_mass_le [NeZero n] (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) :
    ∑ c, massAt b c ≤ 36 * (nontrivialPeaks b).card := by
  obtain ⟨N,hN⟩ := eventual_reduction hu
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes N
  letI := Fact.mk pr
  have hv := hN p hp pr
  rw [sum_massAt]
  calc
    _ ≤ ∑ _F ∈ nontrivialPeaks b, 36 := by
      refine sum_le_sum fun F hf => ?_
      obtain ⟨q,hq⟩ := (mem_nontrivialPeaks.mp hf).1.1
      obtain ⟨r,hr⟩ := project ho hq hv
      simpa using small_cap hr le_rfl
    _ = _ := by simp [mul_comm]

private noncomputable def degreeCost (b : Fin 5 → Row (Fin n)) (c : Fin 5 → Fin 2) :=
  7 * (vertexColor b c).card - 2 * massAt b c

private theorem reservation_discount {F : Finset (Fin n)} {S : Finset (Fin 5 → Fin 2)}
    (hs : Reservation b F S) :
    12 ≤ ∑ c ∈ S, (12 - degreeCost b c) := by
  rcases hs.2 with ⟨one,none⟩ | ⟨two,each⟩
  · calc
      _ = ∑ _c ∈ S, 12 := by simp [one]
      _ ≤ _ := sum_le_sum fun c hc => by simp [degreeCost,none c hc]
  calc
    _ = ∑ _c ∈ S, 6 := by simp [two]
    _ ≤ _ := by
      refine sum_le_sum fun c hc => ?_
      obtain ⟨i,hi⟩ := card_eq_one.mp (each c hc)
      obtain ⟨x,hx,e⟩ := hs.1 c hc
      have h : F ∈ incident b i := mem_incident.mpr
        ⟨mem_nontrivialPeaks.mpr ⟨hx.peak,hx.size⟩,hx.color_subset (by rw [e,hi]; simp)⟩
      have pos : 0 < degree b i := card_pos.mpr ⟨F,h⟩
      have mass : massAt b c = degree b i := by simp [massAt,hi]
      rw [degreeCost,each c hc,mass]
      omega

private theorem degree_cost_budget (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (bound : ∀ c, 7 * (vertexColor b c).card ≤ 2 * massAt b c + 12) :
    (∑ c, degreeCost b c) + 12 * (nontrivialPeaks b).card ≤ 384 := by
  let P := nontrivialPeaks b
  choose S hs using fun i : ↥P =>
    reserve_peak (mem_nontrivialPeaks.mp i.property).1 (mem_nontrivialPeaks.mp i.property).2 ho hu hn
  have disj : Set.PairwiseDisjoint (↑(univ : Finset ↥P)) S := by
    intro i _ j _ ne
    exact (hs i).disjoint (hs j) (fun e => ne (Subtype.ext e))
  have h : 12 * P.card ≤ ∑ c, (12 - degreeCost b c) := calc
    _ = ∑ _i : ↥P, 12 := by simp [mul_comm]
    _ ≤ ∑ i : ↥P, ∑ c ∈ S i, (12 - degreeCost b c) :=
      sum_le_sum fun i _ => reservation_discount (hs i)
    _ = ∑ c ∈ univ.biUnion S, (12 - degreeCost b c) := (sum_biUnion disj).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  refine (Nat.add_le_add_left h _).trans ?_
  rw [← sum_add_distrib]
  have cost (c) : degreeCost b c + (12 - degreeCost b c) = 12 := by
    have := bound c
    unfold degreeCost
    omega
  simp [cost]

theorem many_peaks (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (bound : ∀ c, 7 * (vertexColor b c).card ≤ 2 * massAt b c + 12) :
    9 ≤ (nontrivialPeaks b).card := by
  letI : NeZero n := ⟨by omega⟩
  have h : (∑ c, 7 * (vertexColor b c).card) ≤
      ∑ c, (2 * massAt b c + degreeCost b c) := by
    refine sum_le_sum fun c _ => ?_
    unfold degreeCost
    omega
  rw [← mul_sum,sum_vertexColor_card,sum_add_distrib,← mul_sum] at h
  have := total_mass_le ho hu
  have := degree_cost_budget ho hu hn bound
  omega

assert_kernel_only sum_vertexColor_card
assert_kernel_only sum_massAt
assert_kernel_only total_mass_le
assert_kernel_only many_peaks
#print axioms Zakharov.Lattice.many_peaks
end Zakharov.Lattice
