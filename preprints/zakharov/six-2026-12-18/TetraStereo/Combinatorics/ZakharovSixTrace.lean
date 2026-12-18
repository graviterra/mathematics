import TetraStereo.Combinatorics.EmptySimplexContraction

/-!
# A diagonal trace identity

The indicator of zero contracted against p-2 copies of a weight of
order r has degree at most r. Integrating it against the last copy
retains only the homogeneous term. Doubling that slot counts all labels.
-/

namespace Zakharov.Six
open EmptySimplex.Contraction EmptySimplexPacking Finset

variable {p r : ℕ} {ι : Type} [Fintype ι] {v : ι → Space p r} {w : ι → ZMod p}

private theorem scaled_moment {d : ℤ} {f : Space p r → ZMod p}
    (hf : Low d f) (hw : Kills v w d) (c : ZMod p) :
    ∑ i, w i * f (c • v i) = c ^ d.toNat * ∑ i, w i * f (v i) := by
  induction hf generalizing w with
  | zero => simp
  | @constant d hd a =>
    by_cases h : d = 0
    · simp [h]
    have hz : ∑ i, w i = 0 := by simpa [mon] using hw [] (by simp; omega)
    rw [← sum_mul, hz, zero_mul, mul_zero]
  | add _ _ hf hg =>
    simp only [mul_add, sum_add_distrib, hf hw, hg hw]
  | @step d f j hf ih =>
    by_cases h : d < 0
    · have hz (x) := (low_const hf h.le x x).2 h
      simp [hz]
    let W (i : ι) := w i * v i j
    have hk : Kills v W d := by
      intro l hl
      simpa only [mon, List.map_cons, List.prod_cons, W, mul_assoc] using
        hw (j :: l) (by simp; omega)
    have he (i) : w i * ((c • v i) j * f (c • v i)) = c * (W i * f (c • v i)) := by
      simp only [W, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [he, ← mul_sum]
    rw [ih hk, show (d+1).toNat = d.toNat+1 by omega, pow_succ']
    simp only [mul_assoc, W]

variable [Fact p.Prime]

private theorem double_slot (hv : Hollow p v) (w : ι → ZMod p) (i : ι) :
    (shift v w)^[p-2] spike ((2 : ZMod p) • v i) = w i ^ (p-2) := by
  classical
  have pp := (Fact.out : p.Prime).two_le
  have force (k : ℕ) (h : k+2=p) (t : Fin k → ι)
      (hz : (2 : ZMod p) • v i + ∑ j, v (t j) = 0) : t = fun _ => i := by
    have hv' : Hollow (k+2) v := by rw [h]; exact hv
    let a : Fin (k+2) → ι := Fin.cons i (Fin.cons i t)
    have hs : ∑ j, v (a j) = 0 := by
      simpa only [a, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, two_smul, add_assoc] using hz
    funext j
    exact hv' a hs j.succ.succ 0
  rw [expand, sum_eq_single (fun _ => i)]
  · have hz : (2 : ZMod p) • v i + (p-2) • v i = 0 := by
      rw [two_smul, ← two_nsmul, ← add_nsmul, Nat.add_sub_of_le pp]
      funext j
      simp [nsmul_eq_mul]
    simp only [sum_const, prod_const, card_univ, Fintype.card_fin, hz, spike_zero, mul_one]
  · intro t _ ne
    rw [spike_off (fun hz => ne (force _ (Nat.sub_add_cancel pp) t hz)), mul_zero]
  · simp

theorem trace_card (hv : Hollow p v) (hw : Kills v w r) (hn : w ≠ 0) :
    (Fintype.card ι : ZMod p) = (2 : ZMod p)^r := by
  have pp := (Fact.out : p.Prime).two_le
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hd := low_iterate hw (p-1)
  have hle : (r:ℤ)* ↑(p-1) - ↑(p-1)*r ≤ 0 := by rw [mul_comm]; omega
  have one (x) : (shift v w)^[p-1] spike x = 1 := by
    rw [(low_const hd hle x (v i)).1, diag hv]
    exact ZMod.pow_card_sub_one_eq_one (show w i ≠ 0 from hi)
  have ww (j) : w j ^ (p-1) = 1 := by rw [← diag hv, one]
  have hp : p-1 = (p-2)+1 := by omega
  have key := one 0
  rw [hp, Function.iterate_succ_apply', shift] at key
  simp only [zero_add] at key
  have deg := low_iterate hw (p-2)
  rw [hp, Nat.cast_add, Nat.cast_one, show (r : ℤ)*(↑(p-2)+1)-↑(p-2)*r = r by ring] at deg
  have eq := scaled_moment deg hw 2
  have same (j) : w j * w j ^ (p-2) = 1 := by rw [← pow_succ', ← hp, ww]
  simpa only [double_slot hv, same, key, Int.toNat_natCast, mul_one, sum_const, card_univ,
    nsmul_eq_mul] using eq

end Zakharov.Six
