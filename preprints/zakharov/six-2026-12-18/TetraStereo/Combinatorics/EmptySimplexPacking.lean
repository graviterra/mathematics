import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import TetraStereo.KernelOnly

/-!
# Packing all fixed-size subsets as a weak zero-sum-free family
The order p may be composite. There is no rank or field hypothesis.
-/
namespace EmptySimplexPacking

open Finset
variable {n p k : ℕ} {G : Type*} [AddCommMonoid G]

/-- Every zero sum of length k*p has all multiplicities divisible by p. -/
def Clean (p k : ℕ) (v : Fin n → G) : Prop :=
  ∀ m : Fin n → ℕ, (∑ x, m x) = k * p →
    (∑ x, m x • v x) = 0 → ∀ x, p ∣ m x

/-- Repetitions are allowed. Equality is required at the level of indices. -/
def Hollow {ι : Type*} (p : ℕ) (v : ι → G) : Prop :=
  ∀ a : Fin p → ι, (∑ j, v (a j)) = 0 → ∀ i j, a i = a j

def layer (n k : ℕ) := (univ : Finset (Fin n)).powersetCard k

def readout (v : Fin n → G) (s : ↥(layer n k)) := ∑ x ∈ s.val, v x

theorem layer_hollow {v : Fin n → G} (h : Clean p k v) :
    Hollow p (readout (k := k) v) := by
  intro a ha
  let m (x : Fin n) := #{i : Fin p | x ∈ (a i).val}
  have total : (∑ x, m x) = k * p := by
    calc
      _ = ∑ x, ∑ i : Fin p, if x ∈ (a i).val then 1 else 0 := by simp [m]
      _ = ∑ i : Fin p, (a i).val.card := by rw [sum_comm]; simp
      _ = ∑ _i : Fin p, k := sum_congr rfl fun i _ ↦
        (mem_powersetCard.mp (a i).property).2
      _ = _ := by simp [Nat.mul_comm]
  have zero : (∑ x, m x • v x) = 0 := by
    calc
      _ = ∑ x, ∑ i : Fin p, if x ∈ (a i).val then v x else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const]
      _ = ∑ i, readout v (a i) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← sum_filter]
        simp [readout]
      _ = 0 := ha
  have share (i j : Fin p) (x : Fin n) (hx : x ∈ (a i).val) : x ∈ (a j).val := by
    let s := univ.filter fun l : Fin p ↦ x ∈ (a l).val
    have hi : i ∈ s := mem_filter.mpr ⟨mem_univ i, hx⟩
    have le : p ≤ s.card := Nat.le_of_dvd (card_pos.mpr ⟨i, hi⟩) (h m total zero x)
    have hs : s = univ := s.card_eq_iff_eq_univ.mp
      (le_antisymm s.card_le_univ (by simpa using le))
    exact (mem_filter.mp (show j ∈ s from by rw [hs]; exact mem_univ j)).2
  intro i j
  exact Subtype.ext (Finset.ext fun x ↦ ⟨share i j x, share j i x⟩)

theorem hollow_injective {ι : Type*} {v : ι → G} (hp : 2 ≤ p)
    (expo : ∀ x : G, p • x = 0) (hv : Hollow p v) : Function.Injective v := by
  intro a b hab
  let i : Fin p := ⟨0, by omega⟩
  let j : Fin p := ⟨1, by omega⟩
  let t (l : Fin p) := if l = i then a else b
  have ht : (∑ l, v (t l)) = 0 := by
    calc
      _ = ∑ _l : Fin p, v b := by
        apply sum_congr rfl
        intro l _
        by_cases hl : l = i <;> simp [t, hl, hab]
      _ = 0 := by simp [expo]
  have hji : j ≠ i := by simp [i, j]
  simpa [t, hji] using hv t ht i j

theorem packing {v : Fin n → G} (h : Clean p k v) (hp : 2 ≤ p)
    (expo : ∀ x : G, p • x = 0) :
    ∃ s : Finset G, s.card = n.choose k ∧ Hollow p (fun x : ↥s ↦ (x : G)) := by
  classical
  let f := readout (k := k) v
  have hf : Hollow p f := layer_hollow h
  let s := univ.image f
  refine ⟨s, ?_, ?_⟩
  · unfold s
    rw [card_image_of_injective _ (hollow_injective hp expo hf), card_univ,
        Fintype.card_coe]
    simp [layer]
  · intro a ha
    have exists_b (i : Fin p) : ∃ b, f b = (a i).val := by
      obtain ⟨b, _, hb⟩ := mem_image.mp (a i).property
      exact ⟨b, hb⟩
    choose b hb using exists_b
    have hzero : (∑ i, f (b i)) = 0 := by simpa only [hb] using ha
    intro i j
    apply Subtype.ext
    rw [← hb i, ← hb j, hf b hzero i j]

assert_kernel_only layer_hollow
assert_kernel_only hollow_injective
assert_kernel_only packing

/-- An integral vector in a dilated hypersimplex splits into equal-size rows. -/
theorem decompose {q j : ℕ} (m : Fin n → ℕ)
    (cap : ∀ x, m x ≤ q) (total : (∑ x, m x) = j * q) :
    ∃ a : Fin q → ↥(layer n j), ∀ x,
      m x = ∑ i, if x ∈ (a i).val then 1 else 0 := by
  induction q generalizing m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    intro x
    simp [Nat.eq_zero_of_le_zero (cap x)]
  | succ q ih =>
    let full := univ.filter fun x ↦ m x = q+1
    let live := univ.filter fun x ↦ 0 < m x
    have sub : full ⊆ live := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2 ▸ Nat.succ_pos q⟩
    have small : full.card ≤ j := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
      calc
        _ = ∑ x ∈ full, m x := by
          rw [← sum_congr (rfl : full = full)
            (show ∀ x ∈ full, q + 1 = m x from fun _ hx ↦ (mem_filter.mp hx).2.symm)]
          simp
        _ ≤ ∑ x, m x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
        _ = _ := total
    have large : j ≤ live.card := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
      calc
        _ = ∑ x, m x := total.symm
        _ = ∑ x ∈ live, m x := by
          symm
          apply sum_subset (subset_univ _)
          intro x _ hn
          simp [live] at hn
          omega
        _ ≤ ∑ _x ∈ live, (q+1) := sum_le_sum fun x _ ↦ cap x
        _ = _ := by simp
    obtain ⟨s, hs, hl, hc⟩ := exists_subsuperset_card_eq sub small large
    let b (x : Fin n) := if x ∈ s then 1 else 0
    let rest (x : Fin n) := m x - b x
    have split (x) : m x = b x + rest x := by
      by_cases hx : x ∈ s
      · have ht : 0 < m x := (mem_filter.mp (hl hx)).2
        simp [rest, b, hx]; omega
      · simp [rest, b, hx]
    have nextcap (x) : rest x ≤ q := by
      have h := cap x
      by_cases hx : x ∈ s
      · simp [rest, b, hx]; omega
      · have hne : m x ≠ q+1 := fun he ↦ hx (hs (mem_filter.mpr ⟨mem_univ _, he⟩))
        simp [rest, b, hx]; omega
    have nexttotal : (∑ x, rest x) = j*q := by
      have ht := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun x _ ↦ split x)
      have hb : (∑ x, b x) = j := by simp [b, hc]
      rw [total, sum_add_distrib, hb, Nat.mul_succ] at ht
      omega
    obtain ⟨tail, ht⟩ := ih rest nextcap nexttotal
    let head : ↥(layer n j) := ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hc⟩⟩
    refine ⟨Fin.cons head tail, ?_⟩
    intro x
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact (split x).trans (congrArg (b x + ·) (ht x))

/-- No low-height residue word is equivalent to hollowness on every low layer. -/
def Safe (p k : ℕ) (v : Fin n → G) : Prop :=
  ∀ j ≤ k, ∀ m : Fin n → ℕ, (∀ x, m x < p) → (∑ x, m x) = j*p →
    (∑ x, m x • v x) = 0 → ∀ x, m x = 0

theorem layers_safe {v : Fin n → G} (h : ∀ j ≤ k, Hollow p (readout (k := j) v)) :
    Safe p k v := by
  intro j hj m cap tot hz
  obtain ⟨a, ha⟩ := decompose m (fun x ↦ (cap x).le) tot
  have zero : (∑ i, readout v (a i)) = 0 := by
    calc
      _ = ∑ i, ∑ x, if x ∈ (a i).val then v x else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter]
        simp [readout]
      _ = ∑ x, m x • v x := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [ha x, ← sum_filter, sum_const, sum_boole, Nat.cast_id]
      _ = 0 := hz
  intro x
  have hp := cap x
  let i : Fin p := ⟨0, by omega⟩
  have hi (l : Fin p) := h j hj a zero l i
  have count : m x = ∑ _l : Fin p, if x ∈ (a i).val then 1 else 0 := by
    rw [ha x]
    exact sum_congr rfl fun l _ ↦ by rw [hi l]
  by_cases hx : x ∈ (a i).val <;> simp [hx] at count <;> omega

theorem safe_clean {v : Fin n → G} (hp : 0 < p) (expo : ∀ g : G, p • g = 0)
    (h : Safe p k v) {j : ℕ} (hj : j ≤ k) : Clean p j v := by
  intro m tot hz
  let b (x) := m x % p
  let c (x) := m x / p
  have split (x) : m x = b x + c x * p := by
    rw [Nat.mul_comm]; exact (Nat.mod_add_div (m x) p).symm
  have ht := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun x _ ↦ split x)
  rw [tot, sum_add_distrib, ← sum_mul] at ht
  have newtot : (∑ x, b x) = (j - ∑ x, c x) * p := by
    rw [Nat.sub_mul]; omega
  have newzero : (∑ x, b x • v x) = 0 := by
    calc
      _ = ∑ x, m x • v x := by
        apply sum_congr rfl
        intro x _
        rw [split x, add_nsmul, mul_nsmul, expo, add_zero]
      _ = _ := hz
  intro x
  exact Nat.dvd_of_mod_eq_zero (h _ (le_trans (Nat.sub_le _ _) hj) b
    (fun y ↦ Nat.mod_lt (m y) hp) newtot newzero x)

theorem layers_iff {v : Fin n → G} (hp : 0 < p) (expo : ∀ g : G, p • g = 0) :
    Safe p k v ↔ ∀ j ≤ k, Hollow p (readout (k := j) v) :=
  ⟨fun h _ hj ↦ layer_hollow (safe_clean hp expo h hj), layers_safe⟩

assert_kernel_only decompose
assert_kernel_only layers_safe
assert_kernel_only safe_clean
assert_kernel_only layers_iff

/-- The odd rank-two bound, given the direction counts and second-moment inequality.
    The hypotheses are integral. No primality assumption is needed for this step. -/
theorem odd_rank_two {p a d₀ d₁ d₂ d₃ : ℤ} (hp : 2 ≤ p)
    (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (dirs : d₀ + d₁ + d₂ + d₃ = p + 1)
    (cols : d₁ + 2*d₂ + 3*d₃ = 2*a + 3)
    (moment : (d₁+d₃)*(p-2) ≤ 3*(9*d₀+4*d₁+d₂)) :
    a ≤ p + 1 := by
  by_contra bad
  have low : 5 + 2*d₀ + d₁ ≤ d₃ := by omega
  have bound : 3*d₀ + 2*d₁ + 4 ≤ p := by omega
  by_cases hf : p = 4
  · subst p
    omega
  have five : 5 ≤ p := by omega
  have cost : p + 1 ≤ (11-p)*d₀ := by
    have l := mul_le_mul_of_nonneg_right low (show 0 ≤ p-2 by omega)
    have r := mul_le_mul_of_nonneg_right five h₁
    linarith
  have b := mul_le_mul_of_nonneg_right (show 3*d₀ + 4 ≤ p by omega) h₀
  nlinarith [sq_nonneg (3*d₀ - 2)]

/-- The last combinatorial step in the odd-slack projection induction. -/
theorem odd_projection {m u : ℤ}
    (parity : ∃ w : ℤ, u = 2*w + 1)
    (room : 2*u + 13 ≤ m) (loss : m*(u-3) ≤ 2*u*u-u) : u ≤ 3 := by
  obtain ⟨w, hw⟩ := parity
  by_contra bad
  have five : 5 ≤ u := by omega
  have h := mul_le_mul_of_nonneg_right room (show 0 ≤ u-3 by omega)
  linarith

assert_kernel_only odd_rank_two
assert_kernel_only odd_projection

end EmptySimplexPacking
