import TetraStereo.Combinatorics.EmptySimplexRigidityTight

/-! The sharp odd bound forces the field sum of the columns to vanish. -/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
variable {p n : ℕ} [Fact p.Prime]

theorem unique_annihilator {r : Point p} (hr : r ≠ 0) {d e : Dir p}
    (hd : project d r = 0) (he : project e r = 0) : d = e := by
  by_contra hn
  have hz (f : Dir p) : project f (0 : Point p) = 0 := by cases f <;> simp [project]
  exact hr ((project_pair hn).1 (Prod.ext (hd.trans (hz d).symm) (he.trans (hz e).symm)))

theorem read_sum (G : Fin n → Point p) (r : Point p) :
    read r (∑ i, G i) = (total G r : ZMod p) := by
  have hf : (∑ i, G i).1 = ∑ i, (G i).1 :=
    map_sum (AddMonoidHom.fst _ _) G univ
  have hs : (∑ i, G i).2 = ∑ i, (G i).2 :=
    map_sum (AddMonoidHom.snd _ _) G univ
  simp only [EmptySimplexUpper.read, hf, hs, mul_sum, ← sum_add_distrib,
    total, Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Even if field integrality is omitted from the hypotheses, at the sharp
odd length it is forced by the height lower bounds. -/
theorem odd_sum_zero {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1)) :
    ∑ i, G i = 0 := by
  let d := direction (∑ i, G i)
  have hn' : n = 2*(p+1)+3 := by omega
  obtain ⟨e, he, hm⟩ : ∃ e, e ≠ d ∧ (bundle G e).card = 3 := by
    by_contra! hf
    have hle : (n : ℤ) ≤ 2*(p+1 : ℤ)+1 := by
      rw [← direction_count G]
      calc
        _ ≤ ∑ e : Dir p, ((2 : ℤ) + if e = d then 1 else 0) := by
          apply sum_le_sum
          intro e _
          have := bundle_le (G := G) hn' H e
          by_cases he : e = d
          · rw [if_pos he]; omega
          · rw [if_neg he]
            have := hf e he
            omega
        _ = _ := by rw [sum_add_distrib]; simp [Dir, Fintype.card_option, ZMod.card, mul_comm]
    omega
  obtain ⟨r, hr, hkill⟩ := has_annihilator e
  have ht := total_both G r _ (killed (G := G) hkill)
  rw [hm, show (n : ℤ) = 2*(p : ℤ)+5 by omega] at ht
  push_cast at ht
  have htot : total G r = ((p : ℤ)+1)*p := by
    have h1 := total_ge H r hr
    have h2 := total_ge H (-r) (neg_ne_zero.mpr hr)
    push_cast at h1 h2
    linarith
  have hz : read r (∑ i, G i) = 0 := by
    rw [read_sum, htot]
    simp
  by_contra hne
  rw [read_factor] at hz
  exact he (unique_annihilator hr hkill ((mul_eq_zero.mp hz).resolve_left (factor_ne hne)))

def residual (G : Fin n → Point p) (d : Dir p) : Point p := ∑ i ∈ bundle G d, G i

theorem residual_sum (G : Fin n → Point p) :
    ∑ d, residual G d = ∑ i, G i :=
  sum_fiberwise univ (fun i ↦ direction (G i)) G

theorem remove_pair {G : Fin n → Point p} {d : Dir p} (hpair : Opposite G d) :
    ∃ s ⊆ bundle G d, s.card + 2 = (bundle G d).card ∧ residual G d = ∑ i ∈ s, G i := by
  obtain ⟨i, hi, j, hj, hij, hp⟩ := hpair
  let s := ((bundle G d).erase i).erase j
  have hj' : j ∈ (bundle G d).erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  refine ⟨s, (erase_subset _ _).trans (erase_subset _ _), ?_, ?_⟩
  · have hi' := card_erase_add_one hi
    have hj'' := card_erase_add_one hj'
    unfold s
    omega
  · unfold residual
    rw [← add_sum_erase _ G hi, ← add_sum_erase _ G hj', ← add_assoc, hp, zero_add]

theorem residual_two {G : Fin n → Point p} {d : Dir p} (hpair : Opposite G d)
    (h : (bundle G d).card = 2) : residual G d = 0 := by
  obtain ⟨s, _, hc, hs⟩ := remove_pair hpair
  rw [hs, card_eq_zero.mp (show s.card = 0 by omega), sum_empty]

theorem residual_three {G : Fin n → Point p} {d : Dir p} (hpair : Opposite G d)
    (h : (bundle G d).card = 3) : ∃ i ∈ bundle G d, residual G d = G i := by
  obtain ⟨s, hsub, hc, hs⟩ := remove_pair hpair
  obtain ⟨i, hi⟩ := card_eq_one.mp (show s.card = 1 by omega)
  exact ⟨i, hsub (by simp [hi]), by rw [hs, hi, sum_singleton]⟩

assert_kernel_only odd_sum_zero
end EmptySimplexRigidity
