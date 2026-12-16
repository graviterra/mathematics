import TetraStereo.Combinatorics.PairReserveSlots

/-! # Summing the parity reservations

A carrier pays for one color out of the 32. Two singleton colors work
in place of one empty color if each costs at most half the ordinary limit.
For example the cost of a color with m labels and total degree D can be
the nonnegative part of 7m - 2D, with ordinary limit 11.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n k : ℕ} {b : Fin 5 → Row (Fin n)} {F : Finset (Fin n)}
  {X : Finset (Finset (Fin n))} {x : Fin 5 → ℤ}

theorem Site.empty_of_unique (hx : Site b F x)
    (hu : UnitConfig (fun i j => b j i)) (uniq : ∃! y, Site b F y) :
    vertexColor b (parity x) = ∅ := by
  by_contra h
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨y,hy,ne,_⟩ := hx.midpoint (pair_vertex b i) (hx.distinct hu i).symm
    (mem_filter.mp hi).2.symm
  exact ne (uniq.unique hy hx)

theorem reserve_unique (hu : UnitConfig (fun i j => b j i)) (uniq : ∃! y, Site b F y) :
    ∃ x, Site b F x ∧ vertexColor b (parity x) = ∅ := by
  obtain ⟨x,hx⟩ := uniq.exists
  exact ⟨x,hx,hx.empty_of_unique hu uniq⟩

private theorem sum_reserve (b : Fin 5 → Row (Fin n)) (cost : (Fin 5 → Fin 2) → ℕ)
    (bound : ∀ c, cost c ≤ k)
    (budget : ∀ F ∈ X, ∃ S, Reservation b F S ∧ k ≤ ∑ c ∈ S, (k - cost c)) :
    (∑ c, cost c) + k * X.card ≤ 32 * k := by
  choose S hs lower using fun i : ↥X => budget i.val i.property
  have disj : Set.PairwiseDisjoint (↑(univ : Finset ↥X)) S := by
    intro i _ j _ ne
    exact (hs i).disjoint (hs j) (fun e => ne (Subtype.ext e))
  have h : k * X.card ≤ ∑ c, (k - cost c) := calc
    _ = ∑ _i : ↥X, k := by simp [mul_comm]
    _ ≤ ∑ i : ↥X, ∑ c ∈ S i, (k - cost c) := sum_le_sum fun i _ => lower i
    _ = ∑ c ∈ univ.biUnion S, (k - cost c) := (sum_biUnion disj).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  refine (Nat.add_le_add_left h _).trans ?_
  rw [←sum_add_distrib]
  have e : ∀ c, cost c + (k - cost c) = k := fun c => Nat.add_sub_of_le (bound c)
  simp [e]

theorem reserve_cost (hx : ∀ F ∈ X, Peak b F ∧ 1 < F.card)
    (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (cost : (Fin 5 → Fin 2) → ℕ) (bound : ∀ c, cost c ≤ k)
    (empty : ∀ c, vertexColor b c = ∅ → cost c = 0)
    (single : ∀ c, (vertexColor b c).card = 1 → 2 * cost c ≤ k) :
    (∑ c, cost c) + k * X.card ≤ 32 * k := by
  refine sum_reserve b cost bound fun F hf => ?_
  obtain ⟨S,hs⟩ := reserve_peak (hx F hf).1 (hx F hf).2 ho hu hn
  refine ⟨S,hs,?_⟩
  rcases hs.2 with ⟨one,none⟩|⟨two,each⟩
  · calc
      _ = ∑ _c ∈ S, k := by simp [one]
      _ ≤ _ := sum_le_sum fun c hc => by simp [empty c (none c hc)]
  have h : (∑ _c ∈ S, k) ≤ ∑ c ∈ S, 2 * (k - cost c) := by
    refine sum_le_sum fun c hc => ?_
    have := single c (each c hc)
    omega
  rw [sum_const,two,smul_eq_mul,←mul_sum] at h
  omega

theorem reserve_unique_cost (hu : UnitConfig (fun i j => b j i))
    (uniq : ∀ F ∈ X, ∃! y, Site b F y)
    (cost : (Fin 5 → Fin 2) → ℕ) (bound : ∀ c, cost c ≤ k)
    (empty : ∀ c, vertexColor b c = ∅ → cost c = 0) :
    (∑ c, cost c) + k * X.card ≤ 32 * k := by
  refine sum_reserve b cost bound fun F hf => ?_
  obtain ⟨x,hx,e⟩ := reserve_unique hu (uniq F hf)
  refine ⟨{parity x},⟨?_,.inl ⟨card_singleton _,by simpa using e⟩⟩,?_⟩
  · intro c hc
    exact ⟨x,hx,(mem_singleton.mp hc).symm⟩
  · simp [empty _ e]

assert_kernel_only reserve_unique
assert_kernel_only reserve_cost
assert_kernel_only reserve_unique_cost
#print axioms Zakharov.Lattice.reserve_cost
end Zakharov.Lattice
