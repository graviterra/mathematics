import TetraStereo.Combinatorics.UniversalNerveMultiGap

/-!
# One available orientation per balanced cut

A cut is canonically oriented toward one fixed prime. If the opposite
orientation is the available one, the corresponding bit is inverted.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode

open Finset Nat

variable {W A : Finset ℕ} {F : Finset (Finset ℕ)} {q a p r : ℕ}

def cuts (W : Finset ℕ) (q : ℕ) (F : Finset (Finset ℕ)) (a : ℕ) :=
  (W.powersetCard q).filter fun B => a ∈ B ∧ (B ∈ F ∨ W \ B ∈ F)

def full (W : Finset ℕ) (q : ℕ) (a : ℕ) :=
  (W.powersetCard q).filter fun B => a ∈ B

def Complete (W : Finset ℕ) (q : ℕ) (F : Finset (Finset ℕ)) :=
  ∀ B ∈ W.powersetCard q, B ∈ F ∨ W \ B ∈ F

def diff (F : Finset (Finset ℕ)) (p r : ℕ) :=
  F.filter fun B => ¬ (p ∈ B ↔ r ∈ B)

def dist (F : Finset (Finset ℕ)) (p r : ℕ) := (diff F p r).card

theorem all_cuts (yes : Complete W q F) (a : ℕ) : cuts W q F a = full W q a := by
  ext B
  simp only [cuts,full,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,yes B h.1⟩⟩

theorem complement_layer (w : W.card = 2*q) (b : A ∈ W.powersetCard q) :
    W \ A ∈ W.powersetCard q := by
  obtain ⟨s,c⟩ := mem_powersetCard.mp b
  exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset s]; omega⟩

theorem full_length (pos : 0 < q) (ha : a ∈ W) :
    (full W q a).card = (W.card-1).choose (q-1) := by
  rw [← card_erase_of_mem ha,← card_powersetCard]
  refine card_bij' (fun A _ => A.erase a) (fun B _ => insert a B) ?_ ?_ ?_ ?_
  · intro A h
    obtain ⟨b,e⟩ := mem_filter.mp h
    obtain ⟨s,c⟩ := mem_powersetCard.mp b
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ s,by rw [card_erase_of_mem e,c]⟩
  · intro B h
    obtain ⟨s,c⟩ := mem_powersetCard.mp h
    have na : a ∉ B := fun u => (mem_erase.mp (s u)).1 rfl
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset ha (s.trans (erase_subset _ _)),by rw [card_insert_of_notMem na]; omega⟩,
      mem_insert_self _ _⟩
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · intro B h
    exact erase_insert (fun u => (mem_erase.mp ((mem_powersetCard.mp h).1 u)).1 rfl)

private theorem orient (w : W.card = 2*q) (_ha : a ∈ W) (hp : p ∈ W) (hr : r ∈ W)
    {b : ℕ} (hb : b ∈ W) (h : A ∈ diff (full W q a) p r) :
    (if b ∈ A then A else W \ A) ∈ diff (full W q b) p r ∧
    (if a ∈ (if b ∈ A then A else W \ A) then (if b ∈ A then A else W \ A)
      else W \ (if b ∈ A then A else W \ A)) = A := by
  obtain ⟨m,e⟩ := mem_filter.mp h
  obtain ⟨l,t⟩ := mem_filter.mp m
  by_cases u : b ∈ A
  · simp only [if_pos u,if_pos t]
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨l,u⟩,e⟩,trivial⟩
  have no : a ∉ W \ A := fun z => (mem_sdiff.mp z).2 t
  simp only [if_neg u,if_neg no,sdiff_sdiff_eq_self (mem_powersetCard.mp l).1]
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨complement_layer w l,mem_sdiff.mpr ⟨hb,u⟩⟩,?_⟩,trivial⟩
  simpa only [mem_sdiff,hp,hr,true_and,not_iff_not] using e

theorem reorient (w : W.card = 2*q) (ha : a ∈ W) (hp : p ∈ W) (hr : r ∈ W) :
    dist (full W q a) p r = dist (full W q p) p r := by
  refine card_bij' (fun A _ => if p ∈ A then A else W \ A)
    (fun A _ => if a ∈ A then A else W \ A)
    (fun _ h => (orient w ha hp hr hp h).1) (fun _ h => (orient w hp hp hr ha h).1)
    (fun _ h => (orient w ha hp hr hp h).2) (fun _ h => (orient w hp hp hr ha h).2)

theorem full_distance (w : W.card = 2*q) (ha : a ∈ W) (hp : p ∈ W) (hr : r ∈ W)
    (ne : p ≠ r) : dist (full W q a) p r = (2*q-2).choose (q-1) := by
  have pos : 0 < q := by have := card_pos.mpr ⟨a,ha⟩; omega
  rw [reorient w ha hp hr]
  have eq : diff (full W q p) p r = full (W.erase r) q p := by
    ext B
    simp only [diff,full,mem_filter,mem_powersetCard,subset_iff,mem_erase]
    constructor
    · rintro ⟨⟨⟨s,c⟩,b⟩,e⟩
      exact ⟨⟨fun x hx => ⟨fun xr => e (iff_of_true b (xr ▸ hx)),s hx⟩,c⟩,b⟩
    · rintro ⟨⟨s,c⟩,b⟩
      exact ⟨⟨⟨fun _ h => (s h).2,c⟩,b⟩,fun e => (s (e.mp b)).1 rfl⟩
  rw [dist,eq,full_length pos (mem_erase.mpr ⟨ne,hp⟩),card_erase_of_mem hr,w,Nat.sub_sub]

theorem maximum_code {n : ℕ} [NeZero n] (hn : 3 ≤ n) (w : n.primeFactors.card = 2*q)
    (ha : a ∈ n.primeFactors) {S : Finset ℕ} (h : MinimalFailure n q S)
    (size : S.card = n.primeFactors.card.choose q) :
    let C := cuts n.primeFactors q (S.image (missed n)) a
    C.card = (2*q-1).choose (q-1) ∧
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r → dist C p r = (2*q-2).choose (q-1) := by
  have pos : 0 < q := by have := card_pos.mpr ⟨a,ha⟩; omega
  obtain ⟨all,_⟩ := (multi_extremal hn (by omega : q ≤ n.primeFactors.card) pos).mp ⟨h,size⟩
  have yes : Complete n.primeFactors q (S.image (missed n)) :=
    fun _ b => Or.inl (all.symm ▸ b)
  dsimp only
  rw [all_cuts yes,full_length pos ha,w]
  exact ⟨rfl,fun _ hp _ hr ne => full_distance w ha hp hr ne⟩

/-- If two words match the received bits outside the erasures and their
respective error sets, their distance is at most the combined budget. -/
theorem unique_decode {E X Y : Finset (Finset ℕ)} (readout : Finset ℕ → Prop)
    (a₁ : ∀ B ∈ F, B ∉ E → B ∉ X → (p ∈ B ↔ readout B))
    (a₂ : ∀ B ∈ F, B ∉ E → B ∉ Y → (r ∈ B ↔ readout B))
    {d : ℕ} (sep : p ≠ r → d ≤ dist F p r) (small : E.card + X.card + Y.card < d) :
    p = r := by
  by_contra ne
  have sub : diff F p r ⊆ E ∪ X ∪ Y := by
    intro B h
    obtain ⟨b,e⟩ := mem_filter.mp h
    by_contra no
    simp only [mem_union,not_or] at no
    exact e ((a₁ _ b no.1.1 no.1.2).trans (a₂ _ b no.1.1 no.2).symm)
  exact small.not_ge ((sep ne).trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))))

assert_kernel_only all_cuts
assert_kernel_only complement_layer
assert_kernel_only full_length
assert_kernel_only reorient
assert_kernel_only full_distance
assert_kernel_only maximum_code
assert_kernel_only unique_decode

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode
