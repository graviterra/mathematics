import TetraStereo.Combinatorics.LowPairPoint

/-! # Counting retained vertices after the private reservations

Each of at least eleven nontrivial supports removes a full color's
capacity, even when its reservation consists of two singleton colors.
Colors with no private point are disjoint from every reservation, so
their vacancies give an additional saving.
-/
namespace Zakharov.Lattice

open Finset Family
open scoped Classical

variable {n k : ℕ} {b : Fin 5 → Row (Fin n)} {R : Finset (Fin n)}

theorem retained_sum (b : Fin 5 → Row (Fin n)) (R : Finset (Fin n)) :
    ∑ c, (vertexColor b c ∩ R).card = R.card := by
  have e (c : Fin 5 → Fin 2) :
      vertexColor b c ∩ R = R.filter (fun i => parity (fun j => b j i) = c) := by
    ext i
    simp [vertexColor,and_comm]
  simpa [e] using
    (sum_fiberwise R (fun i => parity (fun j => b j i)) (fun _ => (1 : ℕ)))

private theorem reserved_space (R : Finset (Fin n)) (hk : 2 ≤ k)
    {F : Finset (Fin n)} {S : Finset (Fin 5 → Fin 2)} (hs : Reservation b F S) :
    k ≤ ∑ c ∈ S, (k - (vertexColor b c ∩ R).card) := by
  rcases hs.2 with ⟨one,none⟩ | ⟨two,each⟩
  · calc
      _ = ∑ _c ∈ S, k := by simp [one]
      _ ≤ _ := sum_le_sum fun c hc => by simp [none c hc]
  calc
    _ ≤ ∑ _c ∈ S, (k - 1) := by rw [sum_const,two,smul_eq_mul]; omega
    _ ≤ _ := by
      refine sum_le_sum fun c hc => Nat.sub_le_sub_left ?_ k
      exact (card_le_card inter_subset_left).trans (each c hc).le

theorem low_count (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hk : 2 ≤ k) (bound : ∀ c, (vertexColor b c ∩ R).card ≤ k)
    (C : Finset (Fin 5 → Fin 2)) (free : ∀ c ∈ C, NoPrivate b c) :
    R.card + (11 * k + ∑ c ∈ C, (k - (vertexColor b c ∩ R).card)) ≤ 32 * k := by
  let P := nontrivialPeaks b
  let gap (c) := k - (vertexColor b c ∩ R).card
  choose S hs using fun i : ↥P =>
    reserve_peak (mem_nontrivialPeaks.mp i.property).1 (mem_nontrivialPeaks.mp i.property).2 ho hu hn
  have disj : Set.PairwiseDisjoint (↑(univ : Finset ↥P)) S := by
    intro i _ j _ ne
    exact (hs i).disjoint (hs j) (fun e => ne (Subtype.ext e))
  have dis : Disjoint (univ.biUnion S) C := by
    refine disjoint_left.mpr fun c hc h => ?_
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
    obtain ⟨x,hx,eq⟩ := (hs i).1 c hi
    exact free c h i.val x hx eq
  have base : 11 * k ≤ ∑ c ∈ univ.biUnion S, gap c := calc
    _ ≤ P.card * k := Nat.mul_le_mul_right _ (support_floor ho hu hn)
    _ = ∑ _i : ↥P, k := by simp
    _ ≤ ∑ i : ↥P, ∑ c ∈ S i, gap c := sum_le_sum fun i _ => reserved_space R hk (hs i)
    _ = _ := (sum_biUnion disj).symm
  have all : 11 * k + ∑ c ∈ C, gap c ≤ ∑ c, gap c := calc
    _ ≤ ∑ c ∈ univ.biUnion S, gap c + ∑ c ∈ C, gap c := Nat.add_le_add_right base _
    _ = ∑ c ∈ univ.biUnion S ∪ C, gap c := (sum_union dis).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  refine (Nat.add_le_add_left all _).trans ?_
  rw [← retained_sum b R,← sum_add_distrib]
  have eq (c) : (vertexColor b c ∩ R).card + gap c = k := Nat.add_sub_of_le (bound c)
  simp [eq]

theorem low_big (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (big : 120 ≤ R.card) : ∃ c, 5 ≤ (vertexColor b c ∩ R).card := by
  by_contra! small
  have bound (c) : (vertexColor b c ∩ R).card ≤ 4 := Nat.le_of_lt_succ (small c)
  have le := low_count ho hu hn (by decide : 2 ≤ 4) bound ∅ (by simp)
  rw [sum_empty] at le
  omega

theorem low_budget (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (big : 122 ≤ R.card) (bound : ∀ c, (vertexColor b c ∩ R).card ≤ 6)
    (extra : (∃ c, NoPrivate b c ∧ (vertexColor b c).card ≤ 1) ∨
      (∃ c d, c ≠ d ∧ NoPrivate b c ∧ NoPrivate b d ∧
        (vertexColor b c).card ≤ 2 ∧ (vertexColor b d).card ≤ 2)) : False := by
  have sub (c) : (vertexColor b c ∩ R).card ≤ (vertexColor b c).card :=
    card_le_card inter_subset_left
  rcases extra with ⟨c,hc,small⟩ | ⟨c,d,ne,hc,hd,small,tiny⟩
  · have le := low_count ho hu hn (by decide : 2 ≤ 6) bound {c} (by simpa using hc)
    rw [sum_singleton] at le
    have := sub c
    omega
  have le := low_count ho hu hn (by decide : 2 ≤ 6) bound {c,d} (by simp [hc,hd])
  rw [sum_insert (by simp [ne]),sum_singleton] at le
  have := sub c
  have := sub d
  omega

assert_kernel_only retained_sum
assert_kernel_only low_count
assert_kernel_only low_big
assert_kernel_only low_budget
#print axioms Zakharov.Lattice.low_big
#print axioms Zakharov.Lattice.low_budget
end Zakharov.Lattice
