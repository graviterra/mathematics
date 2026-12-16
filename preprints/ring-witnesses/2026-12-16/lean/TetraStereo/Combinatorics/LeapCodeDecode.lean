import TetraStereo.Combinatorics.LeapCodePlotkin

/-!
# Exact mixed error and erasure threshold

Choose one received word and one common set of erased positions. Each
candidate word can explain the remaining observations using at most the
specified number of altered bits. A disjoint split of the disagreement
positions constructs an ambiguous observation whenever the budget suffices.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode

open Finset Nat

variable {n q a p r e t : ℕ} {F : Finset (Finset ℕ)}

def Confusable (F : Finset (Finset ℕ)) (p r e t : ℕ) :=
  ∃ (readout : Finset ℕ → Prop) (E X Y : Finset (Finset ℕ)),
    E ⊆ F ∧ X ⊆ F \ E ∧ Y ⊆ F \ E ∧ E.card ≤ e ∧ X.card ≤ t ∧ Y.card ≤ t ∧
    (∀ B ∈ F, B ∉ E → B ∉ X → (p ∈ B ↔ readout B)) ∧
    (∀ B ∈ F, B ∉ E → B ∉ Y → (r ∈ B ↔ readout B))

theorem confusable_iff (ne : p ≠ r) :
    Confusable F p r e t ↔ dist F p r ≤ e + 2*t := by
  constructor
  · rintro ⟨readout,E,X,Y,_,_,_,he,hx,hy,one,two⟩
    by_contra! lt
    exact ne (unique_decode readout one two (fun _ => le_rfl) (by omega))
  intro bound
  let D := diff F p r
  have df : D ⊆ F := filter_subset _ _
  change D.card ≤ _ at bound
  obtain ⟨E,ed,ce⟩ := exists_subset_card_eq (min_le_right e D.card)
  let R := D \ E
  have cr : R.card + E.card = D.card := card_sdiff_add_card_eq_card ed
  obtain ⟨X,xr,cx⟩ := exists_subset_card_eq (min_le_right t R.card)
  let Y := R \ X
  have cy : Y.card + X.card = R.card := card_sdiff_add_card_eq_card xr
  have rf : R ⊆ F \ E := fun _ h =>
    mem_sdiff.mpr ⟨df (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  let readout := fun B : Finset ℕ => if B ∈ X then r ∈ B else p ∈ B
  refine ⟨readout,E,X,Y,ed.trans df,xr.trans rf,sdiff_subset.trans rf,
    by omega,by omega,by omega,?_,?_⟩
  · intro B _ _ bx
    simp [readout,bx]
  intro B b be byy
  by_cases bx : B ∈ X
  · simp [readout,bx]
  have same : p ∈ B ↔ r ∈ B := by
    by_contra no
    exact byy (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨b,no⟩,be⟩,bx⟩)
  simpa only [readout,if_neg bx] using same.symm

theorem decode_before_loss [NeZero n] (hn : 3 ≤ n) (w : n.primeFactors.card = 2*q)
    (pos : 1 < q) {S : Finset ℕ} (h : MinimalFailure n q S)
    (near : n.primeFactors.card.choose q < S.card + threshold q)
    (ha : a ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (ne : p ≠ r) :
    ¬ Confusable (cuts n.primeFactors q (S.image (missed n)) a) p r e t ↔
      e + 2*t < (2*q-2).choose (q-1) := by
  obtain ⟨_,dist_eq⟩ := before_loss_code hn w pos h near ha
  rw [confusable_iff ne,dist_eq p hp r hr ne,not_le]

assert_kernel_only confusable_iff
assert_kernel_only decode_before_loss

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode
