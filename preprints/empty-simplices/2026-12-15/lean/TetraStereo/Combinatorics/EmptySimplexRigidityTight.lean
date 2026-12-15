import TetraStereo.Combinatorics.EmptySimplexRigidityEnergy
import TetraStereo.Combinatorics.EmptySimplexUpper

/-! Equality in the height and energy bounds, direction by direction. -/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
variable {p n a s : ℕ} [Fact p.Prime]

def Opposite (G : Fin n → Point p) (d : Dir p) : Prop :=
  ∃ i ∈ bundle G d, ∃ j ∈ bundle G d, i ≠ j ∧ G i + G j = 0

theorem moment_tight {G : Fin n → Point p} (hn : n = 2*a+s) (H : Tall G a)
    (hg : ∀ i, G i ≠ 0)
    (he : (∑ d, oddWeight (bundle G d).card) * ((p : ℤ)-2) =
      3 * ∑ d, ((s : ℤ) - (bundle G d).card)^2) :
    (∑ r, balance G r ^ 2) =
       ((p : ℤ)^2*(p-1)) * ∑ d, ((s : ℤ) - (bundle G d).card)^2 ∧
    ∀ d, (bundle G d).card = 2 ∨ (bundle G d).card = 3 → Opposite G d := by
  have l := balance_lower G hg
  have r := balance_upper hn H
  have eq : (∑ d, oddWeight (bundle G d).card) * ((p : ℤ)^2*(p-1)*(p-2)) =
      3 * (((p : ℤ)^2*(p-1)) * ∑ d, ((s : ℤ) - (bundle G d).card)^2) := by
    convert congrArg (fun z : ℤ ↦ (p : ℤ)^2*(p-1)*z) he using 1 <;> ring_nf
  have e : (∑ r, balance G r ^ 2) =
      ((p : ℤ)^2*(p-1)) * ∑ d, ((s : ℤ) - (bundle G d).card)^2 := by linarith
  refine ⟨e, ?_⟩
  let b i := factor (G i)
  have hb i : b i ≠ 0 := factor_ne (hg i)
  let t d := groupSwing (bundle G d) b
  have ht d : (∑ x, t d x) = 0 := group_mean _ _ (fun i _ ↦ hb i)
  rw [← e] at eq
  simp_rw [byDirection] at eq
  rw [orthogonal t ht, ← mul_sum] at eq
  have es :
      (∑ d, oddWeight (bundle G d).card * ((p : ℤ)*(p-1)*(p-2))) =
      ∑ d, 3 * ∑ x, t d x ^ 2 := by
    rw [← sum_mul, ← mul_sum]
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by have := (Fact.out : p.Prime).pos; omega)
    linarith only [eq]
  have comp d (_ : d ∈ univ) :
      oddWeight (bundle G d).card * ((p : ℤ)*(p-1)*(p-2)) ≤ 3 * ∑ x, t d x ^ 2 :=
    group_energy (bundle G d) b (fun i _ ↦ hb i)
  intro d hd
  have de := (sum_eq_sum_iff_of_le comp).mp es d (mem_univ d)
  obtain ⟨i, hi, j, hj, hij, hsum⟩ := energy_pair (bundle G d) b
    (fun i _ ↦ hb i) hd de.symm
  refine ⟨i, hi, j, hj, hij, ?_⟩
  have lin (r : Point p) : read r (G i) + read r (G j) = 0 := by
    rw [read_factor, read_factor, (mem_filter.mp hi).2, (mem_filter.mp hj).2,
      ← add_mul, hsum, zero_mul]
  exact Prod.ext (by simpa [EmptySimplexUpper.read] using lin (1,0)) (by simpa [EmptySimplexUpper.read] using lin (0,1))

def baseline (p m : ℕ) : ℤ := (p+1 : ℤ)*((m : ℤ)-2)-3

theorem baseline_sum (G : Fin n → Point p) (hn : n = 2*p+5) :
    (∑ d, baseline p (bundle G d).card) = 0 := by
  unfold baseline
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, direction_count, sum_const, sum_const,
    card_univ, Fintype.card_option, ZMod.card, nsmul_eq_mul, nsmul_eq_mul, hn]
  push_cast
  ring

omit [Fact p.Prime] in
theorem cost_standard (m : ℕ) (hm : m = 2 ∨ m = 3) : cost p m = baseline p m := by
  rcases hm with rfl | rfl <;> simp [cost, oddWeight, baseline]
  ring

theorem nonzero {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1)) :
    ∀ i, G i ≠ 0 := by
  intro i hi
  have := zero_column (G := G) (show n = 2*(p+1)+3 by omega) H i hi
  omega

theorem large_cost {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1))
    (hp : 11 ≤ p) : ∀ d, cost p (bundle G d).card = baseline p (bundle G d).card := by
  have hc d (_ : d ∈ univ) : baseline p (bundle G d).card ≤ cost p (bundle G d).card := by
    have hm := bundle_le (G := G) (show n = 2*(p+1)+3 by omega) H d
    generalize (bundle G d).card = m at *
    rcases show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega with rfl | rfl | rfl | rfl <;>
      simp [cost, oddWeight, baseline] <;> linarith
  have he := le_antisymm (sum_le_sum hc)
    ((second_moment G (show n = 2*(p+1)+3 by omega) H (nonzero hn H)).trans_eq
      (baseline_sum G hn).symm)
  exact fun d ↦ ((sum_eq_sum_iff_of_le hc).mp he d (mem_univ d)).symm

theorem standard_counts {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1))
    (hp : p ≤ 3 ∨ 11 < p) : ∀ d, (bundle G d).card = 2 ∨ (bundle G d).card = 3 := by
  have hc d := bundle_le (G := G) (show n = 2*(p+1)+3 by omega) H d
  intro d
  have hm := hc d
  rcases hp with hp | hp
  · have hl : (3 : ℤ) - (bundle G d).card ≤ ∑ e, ((3 : ℤ) - (bundle G e).card) := by
      apply single_le_sum (f := fun e ↦ (3 : ℤ) - (bundle G e).card) _ (mem_univ d)
      intro e _
      have := hc e
      change 0 ≤ (3 : ℤ) - (bundle G e).card
      omega
    rw [sum_sub_distrib, direction_count, sum_const, card_univ, Fintype.card_option,
      ZMod.card, nsmul_eq_mul] at hl
    omega
  · have he := large_cost hn H hp.le d
    generalize (bundle G d).card = m at *
    rcases show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega with rfl | rfl | rfl | rfl <;>
      simp_all [cost, oddWeight, baseline] <;> linarith

assert_kernel_only moment_tight
assert_kernel_only standard_counts

end EmptySimplexRigidity
