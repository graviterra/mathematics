import TetraStereo.Combinatorics.ZakharovSixFailure

/-!
# The remaining alternatives for a failure of stabilization

The reduction is over a characteristic-zero field. In the two-height case
it records both a projective obstruction and a test for any partition into
groups of two directions. No geometric population hypothesis occurs here.
-/

namespace Zakharov.Six
variable {K : Type} [Field K] [CharZero K] {n h k : ℕ}

/-- The rational projection has exactly the indicated dimension. No
nonzero height covector is rational on all its rational affine relations.
There is a surviving comparison, but none uses all labels. -/
structure Reduced (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K) : Prop where
  spans : Spans X
  admissible : Admissible X Y
  unsplit : Unsplit X Y
  full : Full X Y
  some_active : ∃ s, Active X s
  inactive : ¬ Active X Finset.univ

/-- Tests on the four-dimensional projection. All three assertions
are necessary, including for supports with repeated projected sites. -/
structure Obstructed (X : Fin n → Fin 4 → ℚ) (Y : Fin n → Fin 2 → K) : Prop where
  no_frame : ∀ u v : Row K, det u v ≠ 0 →
    ∃ s, Active X s ∧ ¬ Primary (OnBase X s) (frame u v ∘ Y)
  no_three : ∀ p q r : Row K, p ≠ 0 → q ≠ 0 → r ≠ 0 →
    ∃ s, Active X s ∧ ¬ Reads (OnBase X s) Y p ∧
      ¬ Reads (OnBase X s) Y q ∧ ¬ Reads (OnBase X s) Y r
  no_cut : ∀ {G : Type} (group : Supports X → G) (p q : G → Row K),
    (∀ g, p g ≠ 0) → (∀ g, q g ≠ 0) →
    (∀ a : Supports X, Reads (OnBase X a.val) Y (p (group a)) ∨
      Reads (OnBase X a.val) Y (q (group a))) →
    ∀ s, (∀ a b : Supports X, group a ≠ group b → a.val ∩ b.val ⊆ s) → ¬ HasReading X Y s

theorem obstructed_of_large {X : Fin n → Fin 4 → ℚ} {Y : Fin n → Fin 2 → K}
    (hn : L 6 < n) (adm : Admissible X Y) : Obstructed X Y := by
  constructor
  · intro u v hd
    by_contra! he
    exact hn.not_ge (six_frame hd adm (fun s hs => ⟨s, Finset.Subset.refl _, he s hs⟩))
  · intro p q r hp hq hr
    by_contra! he
    apply hn.not_ge
    apply six_three_directions adm hp hq hr
    intro s hs
    by_cases h : Reads (OnBase X s) Y p
    · exact .inl h
    by_cases h' : Reads (OnBase X s) Y q
    · exact .inr (.inl h')
    exact .inr (.inr (he s hs h h'))
  · intro G group p q hp hq hc s hs hr
    obtain ⟨Z, hz⟩ := cut adm.localTest group p q hp hq hc
      (fun a b hab _ hi hj => hs a b hab (Finset.mem_inter.mpr ⟨hi,hj⟩)) hr
    exact hn.not_ge (bound_pair hz)

def Residual (n : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K),
    (∃ (X : Fin n → Fin 2 → ℚ) (Y : Fin n → Fin 4 → K), Reduced X Y) ∨
    (∃ (X : Fin n → Fin 3 → ℚ) (Y : Fin n → Fin 3 → K), Reduced X Y) ∨
    (∃ (X : Fin n → Fin 4 → ℚ) (Y : Fin n → Fin 2 → K), Reduced X Y ∧ Obstructed X Y)

theorem reduced_of_full {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (k+1) → K}
    (hn : L 6 < n) (hd : h ≤ 6) (adm : Admissible X Y) (us : Unsplit X Y)
    (full : Full X Y) : Reduced X Y := by
  obtain ⟨w, hw⟩ := projected_comparison hn hd X
  exact ⟨us.spans, adm, us, full, ⟨_, w, rfl, hw⟩, full.inactive adm⟩

theorem residual_of_two {X : Fin n → Fin 2 → ℚ} {Y : Fin n → Fin 4 → K}
    (hn : L 6 < n) (adm : Admissible X Y) (us : Unsplit X Y) : Residual n := by
  refine ⟨K, inferInstance, inferInstance, ?_⟩
  by_cases h : Full X Y
  · exact .inl ⟨X, Y, reduced_of_full hn (by decide) adm us h⟩
  obtain ⟨U, V, au, su⟩ := promote_unsplit adm us h
  by_cases h' : Full U V
  · exact .inr (.inl ⟨U, V, reduced_of_full hn (by decide) au su h'⟩)
  obtain ⟨A, B, aa, sa⟩ := promote_unsplit au su h'
  by_cases h'' : Full A B
  · exact .inr (.inr ⟨A, B, reduced_of_full hn (by decide) aa sa h'',
      obstructed_of_large hn aa⟩)
  obtain ⟨_, _, ha, _⟩ := promote_unsplit aa sa h''
  exact (hn.not_ge (six_one ha)).elim

theorem failure_residual (five : Stable 5) (bad : ¬ Stable 6) :
    97 ≤ L 6 + 1 ∧ Residual (L 6 + 1) := by
  obtain ⟨K, _, _, X, Y, adm, us⟩ := failure_lift five bad
  exact ⟨Lower.threshold (Nat.lt_succ_self _), residual_of_two (Nat.lt_succ_self _) adm us⟩

theorem stable_of_no_residual (five : Stable 5) (h : ¬ Residual (L 6 + 1)) : Stable 6 :=
  by_contra fun bad => h (failure_residual five bad).2

end Zakharov.Six
