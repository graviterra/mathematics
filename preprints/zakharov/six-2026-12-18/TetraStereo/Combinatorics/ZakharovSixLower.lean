import TetraStereo.ZakharovLower
import Mathlib.Data.Fintype.EquivFin

/-!
# Ninety-six labels in dimension six

A label specifies one complete signed triple and one signed coordinate in
the opposite triple. We work with the intrinsic mixed comparisons. Each
triple has odd coordinate sum, so at least one coordinate in each triple
is fixed on a putative comparison. In one of the triples all remaining
coordinates must also be fixed, forcing the entire label.
-/

noncomputable section

namespace Zakharov.Six.Lower

open Finset

abbrev Label := Bool × Fin 3 × Bool × (Fin 3 → Bool)

def labels : Fin 96 ≃ Label := Fintype.equivOfCardEq (by simp [Label])
def axes : Bool × Fin 3 ≃ Fin 6 := Fintype.equivOfCardEq (by simp)

def sign (s : Bool) : ℤ := if s then 1 else -1

theorem sign_inj : Function.Injective sign := by
  intro a b
  cases a <;> cases b <;> simp [sign]

theorem parity_sign (s : Bool) : (sign s : ZMod 2) = 1 := by
  cases s <;> decide

def coord (x : Label) (b : Bool) (k : Fin 3) : ℤ :=
  if x.1 = b then sign (x.2.2.2 k) else if x.2.1 = k then sign x.2.2.1 else 0

def points : Configuration (Fin 96) 6 :=
  fun i j => coord (labels i) (axes.symm j).1 (axes.symm j).2

theorem bounds (x : Label) (b : Bool) (k : Fin 3) :
    -1 ≤ coord x b k ∧ coord x b k ≤ 1 := by
  unfold coord sign
  split_ifs <;> omega

theorem parity_block (x : Label) (b : Bool) : ∑ k, (coord x b k : ZMod 2) = 1 := by
  by_cases h : x.1 = b
  · simp only [coord, if_pos h, parity_sign]
    decide
  · simp [coord, h, parity_sign]

/-- If the integral signed mean is nonzero modulo two, every term on
the positive side must be the same extremal value. -/
theorem rigid {ι : Type} (w : Comparison ι) (r : ι → ℤ)
    (h : ∀ x, -1 ≤ r x ∧ r x ≤ 1) (ha : w.agrees r)
    (hodd : (∑ j, (w.coeff j : ZMod 2) * (r (w.right j) : ZMod 2)) ≠ 0) :
    ∀ i j, r (w.left i) ≠ 0 ∧ r (w.left i) = r (w.left j) := by
  let m := ∑ j, w.coeff j * r (w.right j)
  have hm : m ≠ 0 := by
    intro hz
    exact hodd (by simpa [m] using congrArg (fun z : ℤ => (z : ZMod 2)) hz)
  change ∑ i, r (w.left i) = (w.len : ℤ) * m at ha
  have hn : (0 : ℤ) ≤ w.len := by omega
  rcases lt_or_gt_of_ne hm with neg | pos
  · have hall (i) : r (w.left i) = -1 := by
      by_contra bad
      have hs : ∑ _k : Fin w.len, (-1 : ℤ) < ∑ k, r (w.left k) :=
        sum_lt_sum (fun k _ => (h _).1) ⟨i, mem_univ i, (h _).1.lt_of_ne (Ne.symm bad)⟩
      have ht := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) hn
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ha] at hs
      exact hs.not_ge ht
    intro i j
    simp [hall]
  · have hall (i) : r (w.left i) = 1 := by
      by_contra bad
      have hs : ∑ k, r (w.left k) < ∑ _k : Fin w.len, (1 : ℤ) :=
        sum_lt_sum (fun k _ => (h _).2) ⟨i, mem_univ i, (h _).2.lt_of_ne bad⟩
      have ht := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) hn
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ha] at hs
      exact hs.not_ge ht
    intro i j
    simp [hall]


/-- A family of parity tests summing to one on every label contains one
test with nonzero signed pairing, because the total signed mass is one. -/
theorem some_odd {ι κ : Type} [Fintype κ] (w : Comparison ι)
    (tests : ι → κ → ZMod 2) (h : ∀ x, ∑ k, tests x k = 1) :
    ∃ k, ∑ j, (w.coeff j : ZMod 2) * tests (w.right j) k ≠ 0 := by
  have total : ∑ k, ∑ j, (w.coeff j : ZMod 2) * tests (w.right j) k = 1 := by
    rw [sum_comm]
    simp only [← mul_sum, h, mul_one]
    simpa using congrArg (fun z : ℤ => (z : ZMod 2)) w.mass
  by_contra! hzero
  simp [hzero] at total

def full (x : Label) (b : Bool) : ZMod 2 := if x.1 = b then 1 else 0

theorem full_parity (x : Label) : ∑ b, full x b = 1 := by simp [full]

/-- If the anchor is nonzero, every other coordinate of the block is
odd precisely when the label uses the full block. -/
theorem off_anchor (x : Label) {b : Bool} {a k : Fin 3}
    (h : coord x b a ≠ 0) (hne : k ≠ a) : (coord x b k : ZMod 2) = full x b := by
  by_cases hb : x.1 = b
  · simp [full, coord, hb, parity_sign]
  · have he : x.2.1 = a := by
      by_contra ha
      simp [coord, hb, ha] at h
    simp [full, coord, hb, he, Ne.symm hne]

theorem identifies (x y : Label) (b : Bool) (a : Fin 3)
    (fix : ∀ k, coord x b k ≠ 0 ∧ coord x b k = coord y b k)
    (other : coord x (!b) a ≠ 0 ∧ coord x (!b) a = coord y (!b) a) : x = y := by
  have full_of_nonzero (z : Label) (hz : ∀ k, coord z b k ≠ 0) : z.1 = b := by
    by_contra hn
    obtain ⟨k, hk⟩ := exists_ne z.2.1
    exact hz k (by simp [coord, hn, Ne.symm hk])
  have hx := full_of_nonzero x fun k => (fix k).1
  have hy := full_of_nonzero y fun k => (fix k).2 ▸ (fix k).1
  have hc : x.2.2.2 = y.2.2.2 := by
    ext k
    apply sign_inj
    simpa [coord, hx, hy] using (fix k).2
  have hx' : x.2.1 = a := by
    by_contra hn
    exact other.1 (by simp [coord, hx, hn])
  have hy' : y.2.1 = a := by
    by_contra hn
    exact other.1 (other.2.trans (by simp [coord, hy, hn]))
  have hs : x.2.2.1 = y.2.2.1 := by
    apply sign_inj
    simpa [coord, hx, hy, hx', hy'] using other.2
  exact Prod.ext (hx.trans hy.symm) (Prod.ext (hx'.trans hy'.symm) (Prod.ext hs hc))

theorem unit : UnitConfig points := by
  intro w hw
  let row (b : Bool) (k : Fin 3) (i : Fin 96) := coord (labels i) b k
  have agrees (b k) : w.agrees (row b k) := by
    simpa [points, row] using hw (axes (b,k))
  have anchor (b : Bool) := some_odd w (fun i k => (row b k i : ZMod 2))
    (fun i => parity_block (labels i) b)
  choose a ha using anchor
  have fixed (b : Bool) := rigid w (row b (a b)) (fun i => bounds (labels i) b (a b))
    (agrees b (a b)) (ha b)
  obtain ⟨b, hb⟩ := some_odd w (fun i => full (labels i)) (fun i => full_parity (labels i))
  have all_fixed (k : Fin 3) :
      ∀ i j, row b k (w.left i) ≠ 0 ∧ row b k (w.left i) = row b k (w.left j) := by
    by_cases he : k = a b
    · rw [he]
      exact fixed b
    apply rigid w (row b k) (fun i => bounds (labels i) b k) (agrees b k)
    intro hz
    apply hb
    refine Eq.trans ?_ hz
    refine sum_congr rfl ?_
    intro j _
    obtain ⟨i, hi⟩ := w.support j
    rw [← hi, show (row b k (w.left i) : ZMod 2) = full (labels (w.left i)) b from
      off_anchor _ (fixed b i i).1 he]
  obtain ⟨i, j, hne⟩ := w.mixed
  exact hne (labels.injective (identifies _ _ b (a (!b))
    (fun k => all_fixed k i j) (fixed (!b) i j)))

theorem ninety_six : 96 ≤ L 6 :=
  le_csSup (lBounded 6) (show 96 ∈ lSizes 6 from ⟨points, unit⟩)

theorem threshold {n : ℕ} (h : L 6 < n) : 97 ≤ n :=
  Nat.succ_le_of_lt (lt_of_le_of_lt ninety_six h)

theorem eventual : ∃ M, ∀ p ≥ M, p.Prime → 96 ≤ weak p 6 := by
  obtain ⟨M, h⟩ := eventual_lower 6
  exact ⟨M, fun p hpM hp => ninety_six.trans (h p hpM hp)⟩

end Zakharov.Six.Lower

assert_kernel_only Zakharov.Six.Lower.ninety_six
assert_kernel_only Zakharov.Six.Lower.eventual
