import TetraStereo.Combinatorics.UniversalNerveMultiGap

/-!
# Sharpness of the deficit and the second largest obstruction

Replace all q-subsets of B by the single missed set B. This saves
precisely choose(|B|,q) − 1 requests. Any candidate contained in B
witnesses the necessity of the new request. Each retained q-subset
is still the unique candidate witnessing the necessity of its row.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
open Nat

def compressed (n q : ℕ) (B : Finset ℕ) :=
  (insert B (n.primeFactors.powersetCard q \ B.powersetCard q)).image (complementShift n)

variable {n q : ℕ} {B : Finset ℕ} (sub : B ⊆ n.primeFactors) (big : q ≤ B.card)
include sub big

omit big in
theorem compressed_size :
    (compressed n q B).card + B.card.choose q = n.primeFactors.card.choose q + 1 := by
  let rest := n.primeFactors.powersetCard q \ B.powersetCard q
  have valid (A : Finset ℕ) (ha : A ∈ insert B rest) : A ⊆ n.primeFactors := by
    rcases Finset.mem_insert.mp ha with rfl | e
    · exact sub
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e).1).1
  have inj : Set.InjOn (complementShift n) (insert B rest : Finset _) := by
    intro A ha C hc e
    have a := congrArg (missed n) e
    rwa [missed_complement (valid A ha),missed_complement (valid C hc)] at a
  have absent : B ∉ rest := by
    intro hb
    obtain ⟨h,e⟩ := Finset.mem_sdiff.mp hb
    exact e (Finset.mem_powersetCard.mpr
      ⟨Finset.Subset.refl _,(Finset.mem_powersetCard.mp h).2⟩)
  have count := Finset.card_sdiff_add_card_eq_card (Finset.powersetCard_mono (n := q) sub)
  rw [Finset.card_powersetCard,Finset.card_powersetCard] at count
  unfold compressed
  rw [Finset.card_image_iff.mpr inj,Finset.card_insert_of_notMem absent]
  unfold rest
  omega

variable [NeZero n] (hn : 3 ≤ n)
include hn

theorem compressed_failure : MinimalFailure n q (compressed n q B) := by
  let rest := n.primeFactors.powersetCard q \ B.powersetCard q
  have hq := big.trans (Finset.card_le_card sub)
  constructor
  · apply (multi_failure hn hq _).mpr
    intro P hp
    obtain ⟨pn,sz⟩ := Finset.mem_powersetCard.mp hp
    by_cases pb : P ⊆ B
    · refine ⟨complementShift n B,Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)),?_⟩
      rwa [missed_complement sub]
    have hr : P ∈ rest :=
      Finset.mem_sdiff.mpr ⟨hp,fun h => pb (Finset.mem_powersetCard.mp h).1⟩
    refine ⟨complementShift n P,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hr)),?_⟩
    rw [missed_complement pn]
  intro T ss
  obtain ⟨k,hk,nk⟩ := Finset.exists_of_ssubset ss
  obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hk
  have pick : ∃ P ∈ n.primeFactors.powersetCard q,
      (P ⊆ B → A = B) ∧ ∀ C ∈ rest, P ⊆ C → A = C := by
    rcases Finset.mem_insert.mp ha with rfl|e
    · obtain ⟨P,pb,sz⟩ := Finset.exists_subset_card_eq big
      refine ⟨P,Finset.mem_powersetCard.mpr ⟨pb.trans sub,sz⟩,fun _ => rfl,?_⟩
      intro C hc pc
      obtain ⟨cn,no⟩ := Finset.mem_sdiff.mp hc
      have eq := Finset.eq_of_subset_of_card_le pc
        (by rw [(Finset.mem_powersetCard.mp cn).2,sz])
      exact (no (Finset.mem_powersetCard.mpr ⟨eq ▸ pb,eq ▸ sz⟩)).elim
    obtain ⟨an,no⟩ := Finset.mem_sdiff.mp e
    have sz := (Finset.mem_powersetCard.mp an).2
    refine ⟨A,an,fun pb => (no (Finset.mem_powersetCard.mpr ⟨pb,sz⟩)).elim,?_⟩
    intro C hc ac
    exact Finset.eq_of_subset_of_card_le ac
      (by rw [(Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hc).1).2,sz])
  obtain ⟨P,hp,base,others⟩ := pick
  refine (multi_candidates hn hq T).mpr ⟨P,hp,?_⟩
  intro j hj miss
  obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp (ss.1 (Finset.mem_coe.mp hj))
  have eq : A = C := by
    rcases Finset.mem_insert.mp hc with rfl|e
    · rw [missed_complement sub] at miss
      exact base miss
    rw [missed_complement (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp e).1).1] at miss
    exact others C e miss
  exact nk (eq.symm ▸ Finset.mem_coe.mp hj)

omit sub big in
/-- Every permissible missed-set size attains the one-request deficit bound. -/
theorem deficit_sharp {b : ℕ} (low : q ≤ b) (high : b ≤ n.primeFactors.card) :
    ∃ S, MinimalFailure n q S ∧ S.card + b.choose q = n.primeFactors.card.choose q + 1 ∧
      ∃ k ∈ S, (missed n k).card = b := by
  obtain ⟨B,bn,sz⟩ := Finset.exists_subset_card_eq high
  have qb : q ≤ B.card := sz.symm ▸ low
  refine ⟨_,compressed_failure bn qb hn,by rw [← sz]; exact compressed_size bn,
    complementShift n B,Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),?_⟩
  rwa [missed_complement bn]

omit sub big in
/-- The runner-up obstruction size differs from the maximum by exactly q. -/
theorem multi_second (pos : 0 < q) (lt : q < n.primeFactors.card) :
    IsGreatest {r : ℕ | r < n.primeFactors.card.choose q ∧
      ∃ S, MinimalFailure n q S ∧ S.card = r} (n.primeFactors.card.choose q - q) := by
  obtain ⟨S,h,sz,_⟩ := deficit_sharp hn (Nat.le_succ q) lt
  rw [Nat.choose_succ_self_right] at sz
  refine ⟨⟨by omega,S,h,by omega⟩,?_⟩
  rintro _ ⟨l,T,ht,rfl⟩
  have := multi_gap hn lt.le ht l
  omega

assert_kernel_only compressed_size
assert_kernel_only compressed_failure
assert_kernel_only deficit_sharp
assert_kernel_only multi_second

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
