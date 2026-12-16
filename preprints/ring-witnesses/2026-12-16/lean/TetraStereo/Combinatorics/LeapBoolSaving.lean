import TetraStereo.Combinatorics.LeapBoolPacks

/-! # Saving a subcube at an all-positive square or two opposite-parity zeros -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

variable {s : Finset (Fin b)} {x y : Word b} {A : Region b}

theorem single_zero_edge {i : Fin b} (hy : inFace {i} x y) (ne : x i ≠ y i)
    (nx : ¬ A x) (ny : ¬ A y) : Packs (inside A {i} x) 0 := by
  have emp (v) : ¬ inside A {i} x v := by
    rintro ⟨av,hv⟩
    by_cases e : v i = x i
    · have eq : v = x := by
        funext k
        by_cases a : k = i
        · exact a.symm ▸ e
        exact hv k (by simp [a])
      exact nx (eq ▸ av)
    have eq : v = y := by
      funext k
      by_cases a : k = i
      · subst k
        exact (Bool.eq_not_of_ne e).trans (Bool.eq_not_of_ne ne.symm).symm
      have h : k ∉ ({i} : Finset (Fin b)) := by simp [a]
      exact (hv k h).trans (hy k h).symm
    exact ny (eq ▸ av)
  exact ⟨∅,by simp,by simp,by simp [emp],by simp⟩

/-- Split at a differing coordinate. Reserve one crossing edge whose two endpoints
have opposite parity to the removed point in each respective half. -/
theorem opposite_saving (hy : inFace s x y) (nx : ¬ A x) (ny : ¬ A y)
    (opp : ¬ (phase x ↔ phase y)) :
    Packs (inside A s x) (2^(s.card-1)-1) := by
  classical
  induction s using Finset.strongInductionOn generalizing A x y with
  | _ s ih =>
    obtain ⟨i,ne⟩ : ∃ i, x i ≠ y i := by
      by_contra! same
      exact opp (by rw [show x = y from funext same])
    have hi : i ∈ s := by
      by_contra no
      exact ne (hy i no).symm
    by_cases e : s.card = 1
    · have eq : s = {i} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
        (by simp [e])).symm
      subst s
      simpa using single_zero_edge hy ne nx ny
    have gt : 1 < s.card := by
      have := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
      omega
    obtain ⟨j,hj,ji⟩ := exists_mem_ne gt i
    let z := toggle x j
    let w := toggle z i
    let D : Region b := fun v => A v ∧ ¬ inFace {i} z v
    have hz : inFace (s.erase i) x z := toggle_in (mem_erase.mpr ⟨ji,hj⟩) x
    have hw : inFace (s.erase i) y w := by
      intro k hk
      by_cases a : k = i
      · subst k
        have v : y i = !x i := Bool.eq_not_of_ne ne.symm
        rw [v]
        simp [w,z,toggle_ne x ji.symm]
      have no : k ∉ s := fun m => hk (mem_erase.mpr ⟨a,m⟩)
      exact (toggle_ne z a).trans ((hz k hk).trans (hy k no).symm)
    have dx : ¬ D x := fun a => nx a.1
    have dy : ¬ D y := fun a => ny a.1
    have dz : ¬ D z := fun a => a.2 (fun _ _ => rfl)
    have dw : ¬ D w := fun a => a.2 (toggle_in (mem_singleton_self _) z)
    have oz : ¬ (phase x ↔ phase z) := toggle_phase x j
    have ow : ¬ (phase z ↔ phase w) := toggle_phase z i
    have oy : ¬ (phase y ↔ phase w) := by grind
    have l := ih _ (erase_ssubset hi) hz dx dz oz
    have r := ih _ (erase_ssubset hi) hw dy dw oy
    have halves := face_split hi hy ne l r
    have e1 : ∀ v, inside A s x v ↔ inside D s x v ∨ inside A {i} z v := by
      intro v
      constructor
      · rintro ⟨a,h⟩
        by_cases yes : inFace {i} z v
        · exact Or.inr ⟨a,yes⟩
        exact Or.inl ⟨⟨a,yes⟩,h⟩
      rintro (⟨⟨a,_⟩,h⟩|⟨a,h⟩)
      · exact ⟨a,h⟩
      refine ⟨a,fun k hk => ?_⟩
      have ki : k ≠ i := fun eq => hk (eq.symm ▸ hi)
      exact (h k (by simp [ki])).trans (hz k (fun m => hk (mem_of_mem_erase m)))
    have merged := packs_glue halves (packs_single (edge_box A i z)) e1
      (fun _ a c => a.1.2 c.2)
    rw [card_erase_of_mem hi] at merged
    apply packs_mono merged
    conv_rhs => rw [show s.card-1 = s.card-1-1+1 by omega,pow_succ]
    have := Nat.two_pow_pos (s.card-1-1)
    omega

def HasSquare (A : Region b) :=
  ∃ s : Finset (Fin b), s.card = 2 ∧ ∃ x, ∀ y, inFace s x y → A y

theorem square_saving {t : Finset (Fin b)} (sub : t ⊆ s) (ct : t.card = 2)
    (full : ∀ y, inFace t x y → A y) :
    Packs (inside A s x) (2^(s.card-1)-1) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases eq : t = s
    · subst s
      have f : inside A t x = inFace t x := by
        funext v
        exact propext ⟨fun h => h.2,fun h => ⟨full _ h,h⟩⟩
      rw [f,ct]
      exact packs_single (face_box _ _)
    obtain ⟨i,hi,miss⟩ := exists_of_ssubset (show t ⊂ s from
      ⟨sub,fun h => eq (Subset.antisymm sub h)⟩)
    have sub' : t ⊆ s.erase i := by
      intro k hk
      exact mem_erase.mpr ⟨fun e => miss (e ▸ hk),sub hk⟩
    have lt := card_le_card sub'
    have pos : 0 < (s.erase i).card := by omega
    have l := ih _ (erase_ssubset hi) sub'
    have r := half_partition A (s.erase i) pos (toggle x i)
    have merged := face_split hi (toggle_in hi x) (by simp) l r
    rw [card_erase_of_mem hi] at merged lt
    apply packs_mono merged
    conv_rhs => rw [show s.card-1 = s.card-1-1+1 by omega,pow_succ]
    omega

assert_kernel_only single_zero_edge
assert_kernel_only opposite_saving
assert_kernel_only square_saving

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
