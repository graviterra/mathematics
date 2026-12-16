import TetraStereo.Combinatorics.LeapCodeThreshold

/-!
# Realizing a family of missed sets and attaining the first loss

Take a balanced partition and enlarge each side by one prime on the other
side. Keep every candidate not covered by either enlargement.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode

open Finset Nat

variable {n q : ℕ} {W B C A : Finset ℕ} {F : Finset (Finset ℕ)}

def PrivateCover (W : Finset ℕ) (q : ℕ) (F : Finset (Finset ℕ)) :=
  (∀ B ∈ F, B ⊆ W) ∧
  (∀ P ∈ W.powersetCard q, ∃ B ∈ F, P ⊆ B) ∧
  ∀ B ∈ F, ∃ P ∈ W.powersetCard q, P ⊆ B ∧ ∀ C ∈ F, P ⊆ C → C = B

theorem realize [NeZero n] (hn : 3 ≤ n) (hq : q ≤ n.primeFactors.card)
    (cover : PrivateCover n.primeFactors q F) :
    ∃ S, MinimalFailure n q S ∧ S.image (missed n) = F ∧ S.card = F.card := by
  let S := F.image (complementShift n)
  have e : S.image (missed n) = F := by
    ext B
    constructor
    · intro x
      obtain ⟨k,hk,rfl⟩ := mem_image.mp x
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hk
      rwa [missed_complement (cover.1 A ha)]
    exact fun hb => mem_image.mpr
      ⟨_,mem_image_of_mem (complementShift n) hb,missed_complement (cover.1 B hb)⟩
  have inj : Set.InjOn (missed n) S := by
    intro i hi j hj eq
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hj
    rw [missed_complement (cover.1 A ha),missed_complement (cover.1 B hb)] at eq
    rw [eq]
  refine ⟨S,⟨(multi_failure hn hq _).mpr ?_,?_⟩,e,by rw [← card_image_iff.mpr inj,e]⟩
  · intro P hp
    obtain ⟨B,hb,s⟩ := cover.2.1 _ hp
    rw [← e] at hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact ⟨i,hi,s⟩
  intro T t
  obtain ⟨i,hi,no⟩ := exists_of_ssubset t
  have row (j : ℕ) (hj : j ∈ S) : missed n j ∈ F :=
    e ▸ mem_image_of_mem (missed n) hj
  obtain ⟨P,hp,_,u⟩ := cover.2.2 _ (row i hi)
  refine (multi_candidates hn hq _).mpr ⟨P,hp,?_⟩
  intro j hj sub
  have js := t.1 (mem_coe.mp hj)
  exact no (inj js hi (u _ (row j js) sub) ▸ mem_coe.mp hj)

def pairRows (W : Finset ℕ) (q : ℕ) (B C : Finset ℕ) :=
  insert B (insert C (W.powersetCard q \ (B.powersetCard q ∪ C.powersetCard q)))

theorem pair_size (pos : 1 < q) (w : W.card = 2*q) (b : B.card = q+1)
    (c : C.card = q+1) (u : B ∪ C = W) :
    (pairRows W q B C).card + threshold q = W.card.choose q := by
  have bn : B ⊆ W := u ▸ subset_union_left
  have cn : C ⊆ W := u ▸ subset_union_right
  let R := W.powersetCard q \ (B.powersetCard q ∪ C.powersetCard q)
  have small {D : Finset ℕ} (d : D ∈ R) : D.card = q :=
    (mem_powersetCard.mp (mem_sdiff.mp d).1).2
  have ne : B ≠ C := by
    intro eq
    rw [eq,union_idempotent] at u
    rw [u,w] at c
    omega
  have bc : B ∉ insert C R := fun h => (mem_insert.mp h).elim ne (fun e => by
    have := small e; omega)
  have nc : C ∉ R := fun h => by have := small h; omega
  have d := card_sdiff_add_card_eq_card (union_subset (powersetCard_mono (n := q) bn)
    (powersetCard_mono cn))
  rw [covering_cost pos w b c u,card_powersetCard] at d
  change R.card + (threshold q + 2) = _ at d
  change (insert B (insert C R)).card + _ = _
  rw [card_insert_of_notMem bc,card_insert_of_notMem nc]
  omega

theorem pair_cover (w : W.card = 2*q) (b : B.card = q+1) (c : C.card = q+1)
    (u : B ∪ C = W) (ha : A ∈ W.powersetCard q) (ab : A ⊆ B) (ac : W \ A ⊆ C)
    (pos : 1 < q) : PrivateCover W q (pairRows W q B C) ∧ ¬ Complete W q (pairRows W q B C) := by
  have bn : B ⊆ W := u ▸ subset_union_left
  have cn : C ⊆ W := u ▸ subset_union_right
  let R := W.powersetCard q \ (B.powersetCard q ∪ C.powersetCard q)
  have small {P D : Finset ℕ} (hp : P ∈ W.powersetCard q) (hd : D ∈ R) (s : P ⊆ D) :
      D = P := (eq_of_subset_of_card_le s (by
        rw [(mem_powersetCard.mp hp).2,(mem_powersetCard.mp (mem_sdiff.mp hd).1).2])).symm
  have missB {P : Finset ℕ} (hp : P ∈ R) : ¬ P ⊆ B := fun h =>
    (mem_sdiff.mp hp).2 (mem_union_left _ (mem_powersetCard.mpr
      ⟨h,(mem_powersetCard.mp (mem_sdiff.mp hp).1).2⟩))
  have missC {P : Finset ℕ} (hp : P ∈ R) : ¬ P ⊆ C := fun h =>
    (mem_sdiff.mp hp).2 (mem_union_right _ (mem_powersetCard.mpr
      ⟨h,(mem_powersetCard.mp (mem_sdiff.mp hp).1).2⟩))
  have excess {D : Finset ℕ} (d : D.card = q+1) (s : A ⊆ D) (t : W \ A ⊆ D) : False := by
    have l := card_le_card (union_subset s t)
    rw [union_sdiff_of_subset (mem_powersetCard.mp ha).1] at l
    omega
  have hc := complement_layer w ha
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro D hd
    rcases mem_insert.mp hd with rfl|e
    · exact bn
    rcases mem_insert.mp e with rfl|f
    · exact cn
    exact (mem_powersetCard.mp (mem_sdiff.mp f).1).1
  · intro P hp
    by_cases e : P ∈ B.powersetCard q ∪ C.powersetCard q
    · rcases mem_union.mp e with i|i
      · exact ⟨B,mem_insert_self _ _,(mem_powersetCard.mp i).1⟩
      exact ⟨C,mem_insert_of_mem (mem_insert_self _ _),(mem_powersetCard.mp i).1⟩
    exact ⟨P,mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨hp,e⟩)),Subset.refl _⟩
  · intro D hd
    rcases mem_insert.mp hd with rfl|e
    · refine ⟨A,ha,ab,?_⟩
      intro E he s
      rcases mem_insert.mp he with eq|m
      · exact eq
      rcases mem_insert.mp m with eq|t
      · exact (excess c (eq ▸ s) ac).elim
      exact (missB (small ha t s ▸ t) ab).elim
    rcases mem_insert.mp e with rfl|f
    · refine ⟨W \ A,hc,ac,?_⟩
      intro E he s
      rcases mem_insert.mp he with eq|m
      · exact (excess b ab (eq ▸ s)).elim
      rcases mem_insert.mp m with eq|t
      · exact eq
      exact (missC (small hc t s ▸ t) ac).elim
    refine ⟨D,(mem_sdiff.mp f).1,Subset.refl _,?_⟩
    intro E he s
    rcases mem_insert.mp he with eq|m
    · exact (missB f (eq ▸ s)).elim
    rcases mem_insert.mp m with eq|t
    · exact (missC f (eq ▸ s)).elim
    exact small (mem_sdiff.mp f).1 t s
  intro yes
  have sz {P : Finset ℕ} (hp : P ∈ W.powersetCard q) (m : P ∈ pairRows W q B C) : P ∈ R := by
    have := (mem_powersetCard.mp hp).2
    rcases mem_insert.mp m with rfl|e
    · omega
    rcases mem_insert.mp e with rfl|e
    · omega
    exact e
  exact (yes A ha).elim (fun e => missB (sz ha e) ab) (fun e => missC (sz hc e) ac)

theorem loss_attained [NeZero n] (hn : 3 ≤ n) (w : n.primeFactors.card = 2*q)
    (pos : 1 < q) :
    ∃ S, MinimalFailure n q S ∧ S.card + threshold q = n.primeFactors.card.choose q ∧
      ¬ Complete n.primeFactors q (S.image (missed n)) := by
  have hq : q ≤ n.primeFactors.card := by omega
  obtain ⟨A,ha⟩ := powersetCard_nonempty.mpr hq
  have hc := complement_layer w ha
  obtain ⟨an,sz⟩ := mem_powersetCard.mp ha
  obtain ⟨cn,t⟩ := mem_powersetCard.mp hc
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (n.primeFactors \ A).card by omega)
  let B := insert y A
  let C := insert x (n.primeFactors \ A)
  have b : B.card = q+1 := by unfold B; rw [card_insert_of_notMem (mem_sdiff.mp hy).2,sz]
  have c : C.card = q+1 := by
    unfold C
    rw [card_insert_of_notMem (fun u => (mem_sdiff.mp u).2 hx),t]
  have u : B ∪ C = n.primeFactors := by
    refine Subset.antisymm (union_subset (insert_subset (cn hy) an) (insert_subset (an hx) cn)) ?_
    have a : A ∪ (n.primeFactors \ A) ⊆ B ∪ C :=
      union_subset_union (subset_insert _ _) (subset_insert _ _)
    rwa [union_sdiff_of_subset an] at a
  obtain ⟨cover,no⟩ := pair_cover w b c u ha (subset_insert _ _) (subset_insert _ _) pos
  obtain ⟨S,h,e,size⟩ := realize hn hq cover
  exact ⟨S,h,by rw [size,pair_size pos w b c u],by rwa [e]⟩

assert_kernel_only realize
assert_kernel_only pair_size
assert_kernel_only pair_cover
assert_kernel_only loss_attained

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode
