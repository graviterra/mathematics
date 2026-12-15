import TetraStereo.Combinatorics.EmptySimplexRigidityGrid
import TetraStereo.Combinatorics.EmptySimplexRigidity

/-! Split the moment inequality into exact nonnegative losses by direction. -/
namespace EmptySimplexRigidity
open EmptySimplexUpper Finset
variable {p n : ℕ} [Fact p.Prime]

def row (d : Dir p) (a : ZMod p) : Point p := (a * (normal d).1, a * (normal d).2)

theorem row_ne (d : Dir p) {a : ZMod p} (ha : a ≠ 0) : row d a ≠ 0 := by
  cases d <;> simp [row, normal, ha]

theorem row_ann (d : Dir p) (a : ZMod p) : project d (row d a) = 0 := by
  cases d <;> simp [project, row, normal, mul_comm]

theorem read_row (d : Dir p) (a : ZMod p) (v : Point p) :
    read (row d a) v = coord d v * a := by
  simp only [row, coord, EmptySimplexUpper.read]
  ring

def gap (G : Fin n → Point p) (d : Dir p) (a : ZMod p) : ℤ :=
  (p : ℤ)^2 * (3 - (bundle G d).card)^2 - balance G (row d a)^2

def U (G : Fin n → Point p) (d : Dir p) : ℤ :=
  3 * ∑ a ∈ univ.erase 0, gap G d a

def L (G : Fin n → Point p) (d : Dir p) : ℤ :=
  (p : ℤ) * (3 * (∑ x, groupSwing (bundle G d) (fun i ↦ factor (G i)) x ^ 2) -
      oddWeight (bundle G d).card * ((p : ℤ)*(p-1)*(p-2)))

theorem gap_nonneg {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1))
    (d : Dir p) (a : ZMod p) (ha : a ≠ 0) : 0 ≤ gap G d a := by
  apply sub_nonneg.mpr
  simpa using (support (G := G) (show n = 2*(p+1)+3 by omega) H _ (row_ne d ha)
    _ (killed (row_ann d a))).2

theorem U_nonneg {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1))
    (d : Dir p) : 0 ≤ U G d :=
  mul_nonneg (by decide) (sum_nonneg fun a ha ↦ gap_nonneg hn H d a (mem_erase.mp ha).1)

theorem L_nonneg {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1))
    (d : Dir p) : 0 ≤ L G d :=
  mul_nonneg (Int.natCast_nonneg p) (sub_nonneg.mpr (group_energy _ _
    (fun i _ ↦ factor_ne (nonzero hn H i))))

theorem L_zero_pair {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1))
    {d : Dir p} (hm : (bundle G d).card = 2 ∨ (bundle G d).card = 3)
    (hl : L G d = 0) : Opposite G d := by
  have hp : (p : ℤ) ≠ 0 := by have := (Fact.out : p.Prime).pos; omega
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left hp)
  obtain ⟨i, hi, j, hj, hij, hsum⟩ := energy_pair (bundle G d) (fun i ↦ factor (G i))
    (fun i _ ↦ factor_ne (nonzero hn H i)) hm he
  refine ⟨i, hi, j, hj, hij, ?_⟩
  have lin (r : Point p) : read r (G i) + read r (G j) = 0 := by
    rw [read_factor, read_factor, (mem_filter.mp hi).2, (mem_filter.mp hj).2,
      ← add_mul, hsum, zero_mul]
  exact Prod.ext (by simpa [EmptySimplexUpper.read] using lin (1,0))
    (by simpa [EmptySimplexUpper.read] using lin (0,1))

theorem U_zero_gap {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1))
    {d : Dir p} (hu : U G d = 0) {a : ZMod p} (ha : a ≠ 0) : gap G d a = 0 := by
  have h := (mul_eq_zero.mp hu).resolve_left (show (3 : ℤ) ≠ 0 by decide)
  have nn (a : ZMod p) (ha : a ∈ univ.erase 0) : 0 ≤ gap G d a :=
    gap_nonneg hn H d a (mem_erase.mp ha).1
  exact (sum_eq_zero_iff_of_nonneg nn).mp h a (mem_erase.mpr ⟨ha,mem_univ _⟩)

private theorem row_decomposition (G : Fin n → Point p) :
    (∑ d, ∑ a ∈ univ.erase 0, balance G (row d a)^2) = ∑ r, balance G r ^ 2 := by
  choose k hk using (exists_killed (p := p))
  have hz : balance G 0 = 0 := by simp [balance, EmptySimplexUpper.read]
  have he : (∑ r, balance G r ^ 2) = ∑ r ∈ univ.erase 0, balance G r ^ 2 := by
    rw [← add_sum_erase _ (fun r ↦ balance G r ^ 2) (mem_univ 0), hz]
    simp
  rw [he, ← sum_fiberwise _ k]
  apply sum_congr rfl
  intro d _
  apply sum_bij (fun a _ ↦ row d a)
  · intro a ha
    have hr := row_ne d (mem_erase.mp ha).1
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hr, mem_univ _⟩,
      unique_annihilator hr (hk _) (row_ann d a)⟩
  · intro a _ b _ heq
    cases d <;> simp [row, normal] at heq <;> tauto
  · intro r hr
    obtain ⟨h, hkr⟩ := mem_filter.mp hr
    have hr0 := (mem_erase.mp h).1
    have hd : project d r = 0 := hkr ▸ hk r
    obtain ⟨a, ha⟩ : ∃ a, row d a = r := by
      cases d with
      | none =>
        refine ⟨r.1, Prod.ext ?_ ?_⟩
        · simp [row, normal]
        · simpa [row, normal] using hd.symm
      | some t =>
        refine ⟨r.2, Prod.ext ?_ ?_⟩
        · simp only [project] at hd
          rw [add_eq_zero_iff_eq_neg] at hd
          simp [row, normal, hd, mul_comm]
        · simp [row, normal]
    exact ⟨a, mem_erase.mpr ⟨fun h0 ↦ hr0 (by rw [← ha, h0]; simp [row]), mem_univ _⟩, ha⟩
  · intro _ _
    rfl

theorem slack_sum {G : Fin n → Point p} (hn : n = 2*p+5) (H : Tall G (p+1)) :
    (∑ d, L G d) + (∑ d, U G d) = -((p : ℤ)^2*(p-1)) * ∑ d, cost p (bundle G d).card := by
  let t d := groupSwing (bundle G d) (fun i ↦ factor (G i))
  have ht d : (∑ x, t d x) = 0 := group_mean _ _ (fun i _ ↦ factor_ne (nonzero hn H i))
  have he : (∑ r, balance G r ^ 2) = (p : ℤ) * ∑ d, ∑ x, t d x ^ 2 := by
    simp_rw [byDirection]
    rw [orthogonal t ht, ← mul_sum]
  have hU : (∑ d, U G d) =
      3 * (((p : ℤ)-1) * (p : ℤ)^2 * (∑ d, (3 - ((bundle G d).card : ℤ))^2) -
        ∑ r, balance G r ^ 2) := by
    unfold U gap
    have hc : ((univ.erase (0 : ZMod p)).card : ℤ) = (p : ℤ)-1 := by
      rw [card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
      have := (Fact.out : p.Prime).pos
      omega
    simp_rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
    rw [← mul_sum, sum_sub_distrib, row_decomposition, ← mul_sum, ← mul_sum]
    ring
  rw [hU, he]
  unfold L cost t
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib,
    ← sum_mul, ← mul_sum]
  ring

assert_kernel_only slack_sum
end EmptySimplexRigidity
