import TetraStereo.Combinatorics.LeapCodeSharp

/-!
# When can two primes have identical responses on every actual row?

After identifying primes with the same responses the projected rows still
cover the candidate layer. Private candidates give the sharp upper bound.
Lifting the complete layer on one fewer prime attains it.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode

open Finset Nat

variable {n q p r : ℕ} {W V S : Finset ℕ}

/-- Agreement on all tested exponents, before removing repeated cuts. -/
def Twins (S : Finset ℕ) (p r : ℕ) := ∀ k ∈ S, p ∣ k ↔ r ∣ k

/-- The representative map need not be injective or canonical. -/
theorem representative_bound [NeZero n] (hn : 3 ≤ n) (hq : q ≤ n.primeFactors.card)
    (h : MinimalFailure n q S) (sv : V ⊆ n.primeFactors) (f : ℕ → ℕ)
    (rep : ∀ p ∈ n.primeFactors, f p ∈ V ∧ Twins S p (f p)) :
    S.card ≤ V.card.choose (min q V.card) := by
  let m := min q V.card
  have pick (k : ↥S) : ∃ A ∈ V.powersetCard m, ∀ j ∈ S, A ⊆ missed n j → j = k.val := by
    obtain ⟨P,hp,_,un⟩ := private_row hn hq h k.property
    obtain ⟨pn,sz⟩ := mem_powersetCard.mp hp
    have sub : P.image f ⊆ V := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (rep x (pn hx)).1
    have small : (P.image f).card ≤ m :=
      le_min (card_image_le.trans sz.le) (card_le_card sub)
    obtain ⟨A,pa,av,c⟩ := exists_subsuperset_card_eq sub small (min_le_right q V.card)
    refine ⟨A,mem_powersetCard.mpr ⟨av,c⟩,?_⟩
    intro j hj s
    apply un j hj
    intro x hx
    have z := (mem_filter.mp (s (pa (mem_image_of_mem f hx)))).2
    exact mem_filter.mpr ⟨pn hx,fun d => z (((rep x (pn hx)).2 j hj).mp d)⟩
  choose g sub u using pick
  have inj : Function.Injective g := by
    intro i j e
    obtain ⟨av,sz⟩ := mem_powersetCard.mp (sub i)
    obtain ⟨P,ap,pn,c⟩ := exists_subsuperset_card_eq (av.trans sv)
      (sz.le.trans (min_le_left _ _)) hq
    obtain ⟨k,hk,s⟩ := (multi_failure hn hq _).mp h.1 P (mem_powersetCard.mpr ⟨pn,c⟩)
    exact Subtype.ext ((u i k hk (ap.trans s)).symm.trans (u j k hk ((e ▸ ap).trans s)))
  have bound : univ.image g ⊆ V.powersetCard m := by
    intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact sub i
  have c := card_le_card bound
  rw [card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,card_powersetCard] at c
  exact c

def merge (p r x : ℕ) := if x = p then r else x

theorem merge_mem (_hp : p ∈ W) (hr : r ∈ W) (ne : p ≠ r) {x : ℕ} (hx : x ∈ W) :
    merge p r x ∈ W.erase p := by
  by_cases e : x = p
  · exact by simpa [merge,e] using (mem_erase.mpr ⟨ne.symm,hr⟩ : r ∈ W.erase p)
  exact by simpa [merge,e] using (mem_erase.mpr ⟨e,hx⟩ : x ∈ W.erase p)

theorem collision_bound [NeZero n] (hn : 3 ≤ n) (w : n.primeFactors.card = 2*q)
    (h : MinimalFailure n q S) (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (ne : p ≠ r) (same : Twins S p r) : S.card ≤ (2*q-1).choose q := by
  have rep (x : ℕ) (hx : x ∈ n.primeFactors) :
      merge p r x ∈ n.primeFactors.erase p ∧ Twins S x (merge p r x) := by
    refine ⟨merge_mem hp hr ne hx,?_⟩
    by_cases e : x = p
    · simpa only [merge,e,if_pos rfl] using same
    simp [merge,e,Twins]
  have bound := representative_bound hn (by omega) h (erase_subset _ _) _ rep
  have := card_pos.mpr ⟨p,hp⟩
  rwa [card_erase_of_mem hp,w,min_eq_left (by omega : q ≤ 2*q-1)] at bound

def liftRow (W : Finset ℕ) (p r : ℕ) (A : Finset ℕ) :=
  W.filter fun x => merge p r x ∈ A

theorem lift_trace {A : Finset ℕ} (sub : A ⊆ W.erase p) :
    (liftRow W p r A).erase p = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,z⟩ := mem_erase.mp hx
    simpa [merge,e] using (mem_filter.mp z).2
  intro hx
  obtain ⟨e,z⟩ := mem_erase.mp (sub hx)
  exact mem_erase.mpr ⟨e,mem_filter.mpr ⟨z,by simpa [merge,e] using hx⟩⟩

theorem folded_cover (hp : p ∈ W) (hr : r ∈ W) (ne : p ≠ r) (hq : q ≤ (W.erase p).card) :
    PrivateCover W q (((W.erase p).powersetCard q).image (liftRow W p r)) := by
  refine ⟨?_,?_,?_⟩
  · intro D hd
    obtain ⟨A,_,rfl⟩ := mem_image.mp hd
    exact filter_subset _ _
  · intro P h
    obtain ⟨pn,sz⟩ := mem_powersetCard.mp h
    have sub : P.image (merge p r) ⊆ W.erase p := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact merge_mem hp hr ne (pn hy)
    obtain ⟨A,pa,av,c⟩ := exists_subsuperset_card_eq sub (card_image_le.trans sz.le) hq
    refine ⟨_,mem_image_of_mem (liftRow W p r) (mem_powersetCard.mpr ⟨av,c⟩),?_⟩
    exact fun x hx => mem_filter.mpr ⟨pn hx,pa (mem_image_of_mem _ hx)⟩
  intro D hd
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hd
  obtain ⟨av,sz⟩ := mem_powersetCard.mp ha
  refine ⟨A,mem_powersetCard.mpr ⟨av.trans (erase_subset _ _),sz⟩,?_,?_⟩
  · exact (subset_of_eq (lift_trace (r := r) av).symm).trans (erase_subset _ _)
  intro E he s
  obtain ⟨B,hb,rfl⟩ := mem_image.mp he
  obtain ⟨bv,c⟩ := mem_powersetCard.mp hb
  have sub : A ⊆ B := by
    rw [← lift_trace (r := r) bv]
    exact fun x hx => mem_erase.mpr ⟨(mem_erase.mp (av hx)).1,s hx⟩
  rw [eq_of_subset_of_card_le sub (by omega)]

theorem collision_attained [NeZero n] (hn : 3 ≤ n) (w : n.primeFactors.card = 2*q)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (ne : p ≠ r) :
    ∃ S, MinimalFailure n q S ∧ S.card = (2*q-1).choose q ∧ Twins S p r := by
  have := card_pos.mpr ⟨p,hp⟩
  have c : (n.primeFactors.erase p).card = 2*q-1 := by rw [card_erase_of_mem hp,w]
  obtain ⟨S,h,eq,sz⟩ := realize hn (by omega : q ≤ n.primeFactors.card)
    (folded_cover hp hr ne (by omega))
  have inj : Set.InjOn (liftRow n.primeFactors p r) ((n.primeFactors.erase p).powersetCard q) := by
    intro A ha B hb e
    have l := congrArg (fun T : Finset ℕ => T.erase p) e
    change (liftRow _ _ _ A).erase p = (liftRow _ _ _ B).erase p at l
    rwa [lift_trace (mem_powersetCard.mp (mem_coe.mp ha)).1,lift_trace (mem_powersetCard.mp (mem_coe.mp hb)).1] at l
  refine ⟨S,h,by rw [sz,card_image_iff.mpr inj,card_powersetCard,c],?_⟩
  intro k hk
  have m : missed n k ∈ S.image (missed n) := mem_image_of_mem _ hk
  rw [eq] at m
  obtain ⟨A,_,e⟩ := mem_image.mp m
  have b : p ∈ missed n k ↔ r ∈ missed n k := by
    rw [← e]
    simp [liftRow,merge,hp,hr,ne.symm]
  simpa only [missed,mem_filter,hp,hr,true_and,not_iff_not] using b

assert_kernel_only representative_bound
assert_kernel_only merge_mem
assert_kernel_only collision_bound
assert_kernel_only lift_trace
assert_kernel_only folded_cover
assert_kernel_only collision_attained

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode
