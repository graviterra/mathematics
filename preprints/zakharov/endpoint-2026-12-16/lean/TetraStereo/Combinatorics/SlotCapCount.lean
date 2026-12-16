import TetraStereo.Combinatorics.SlotCap
import TetraStereo.Combinatorics.SlotDegreeCount

/-! # A weighted bound for the number of nontrivial supports

Charge a for each vertex and credit d for every incidence. Each color
can cost k. A singleton in a reservation has positive degree, so it
can cost at most a − d, truncated at zero. If twice this is at most k,
one reservation saves k. With a = 4, d = 1 and k = 7 the resulting
inequality is 4n ≤ 224 + 27P, forcing at least eleven supports.
-/

namespace Zakharov.Lattice
open Finset Family
open scoped Classical

variable {n a d k : ℕ} {b : Fin 5 → Row (Fin n)}

theorem total_mass_le_34 (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) :
    ∑ c, massAt b c ≤ 34 * (nontrivialPeaks b).card := by
  rw [sum_massAt]
  calc
    _ ≤ ∑ _F ∈ nontrivialPeaks b, 34 :=
      sum_le_sum fun _ hf => peak_cap_34 ho hu (mem_nontrivialPeaks.mp hf).1
    _ = _ := by simp [mul_comm]

private noncomputable def slotCost (b : Fin 5 → Row (Fin n)) (a d : ℕ) (c : Fin 5 → Fin 2) :=
  a * (vertexColor b c).card - d * massAt b c

private theorem slot_discount {F : Finset (Fin n)} {S : Finset (Fin 5 → Fin 2)}
    (single : 2 * (a - d) ≤ k) (hs : Reservation b F S) :
    k ≤ ∑ c ∈ S, (k - slotCost b a d c) := by
  rcases hs.2 with ⟨one,none⟩ | ⟨two,each⟩
  · calc
      _ = ∑ _c ∈ S, k := by simp [one]
      _ ≤ _ := sum_le_sum fun c hc => by simp [slotCost,none c hc]
  calc
    _ ≤ ∑ _c ∈ S, (k - (a - d)) := by rw [sum_const,two,smul_eq_mul]; omega
    _ ≤ _ := by
      refine sum_le_sum fun c hc => ?_
      obtain ⟨i,hi⟩ := card_eq_one.mp (each c hc)
      obtain ⟨x,hx,e⟩ := hs.1 c hc
      have h : F ∈ incident b i := mem_incident.mpr
        ⟨mem_nontrivialPeaks.mpr ⟨hx.peak,hx.size⟩,hx.color_subset (by rw [e,hi]; simp)⟩
      have pos : 0 < degree b i := card_pos.mpr ⟨F,h⟩
      have mass : massAt b c = degree b i := by simp [massAt,hi]
      rw [slotCost,each c hc,mass,mul_one]
      have le : d ≤ d * degree b i := Nat.le_mul_of_pos_right d pos
      omega

theorem peak_budget (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (single : 2 * (a - d) ≤ k)
    (bound : ∀ c, a * (vertexColor b c).card ≤ d * massAt b c + k) :
    a * n + k * (nontrivialPeaks b).card ≤ d * (34 * (nontrivialPeaks b).card) + 32 * k := by
  let P := nontrivialPeaks b
  choose S hs using fun i : ↥P =>
    reserve_peak (mem_nontrivialPeaks.mp i.property).1 (mem_nontrivialPeaks.mp i.property).2 ho hu hn
  have disj : Set.PairwiseDisjoint (↑(univ : Finset ↥P)) S := by
    intro i _ j _ ne
    exact (hs i).disjoint (hs j) (fun e => ne (Subtype.ext e))
  have h : k * P.card ≤ ∑ c, (k - slotCost b a d c) := calc
    _ = ∑ _i : ↥P, k := by simp [mul_comm]
    _ ≤ ∑ i : ↥P, ∑ c ∈ S i, (k - slotCost b a d c) :=
      sum_le_sum fun i _ => slot_discount single (hs i)
    _ = ∑ c ∈ univ.biUnion S, (k - slotCost b a d c) := (sum_biUnion disj).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have hsum : ∑ c, (a * (vertexColor b c).card + (k - slotCost b a d c)) ≤
      ∑ c, (d * massAt b c + k) := by
    refine sum_le_sum fun c _ => ?_
    have := bound c
    unfold slotCost
    omega
  rw [sum_add_distrib,← mul_sum,sum_vertexColor_card,sum_add_distrib,← mul_sum] at hsum
  have allColors : (∑ _c : Fin 5 → Fin 2, k) = 32 * k := by simp
  rw [allColors] at hsum
  exact (Nat.add_le_add_left h _).trans
    (hsum.trans (Nat.add_le_add_right (Nat.mul_le_mul_left d (total_mass_le_34 ho hu)) _))

theorem eleven_peaks (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (bound : ∀ c, 4 * (vertexColor b c).card ≤ massAt b c + 7) :
    11 ≤ (nontrivialPeaks b).card := by
  have := peak_budget (a:=4) (d:=1) (k:=7) ho hu hn (by decide) (by simpa using bound)
  omega

assert_kernel_only total_mass_le_34
assert_kernel_only peak_budget
assert_kernel_only eleven_peaks
#print axioms Zakharov.Lattice.eleven_peaks
end Zakharov.Lattice
