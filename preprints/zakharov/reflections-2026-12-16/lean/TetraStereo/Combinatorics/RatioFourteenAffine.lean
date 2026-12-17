import TetraStereo.Combinatorics.RatioFive

/-! # Every five labels are affinely independent in the presence of a cubic marker

Multiplying an affine dependence by the coordinate ratios, shifted so
one ratio is zero, leaves a centered dependence on one fewer label.
A centered dependence on at most four labels must have total mass zero,
as otherwise those labels span the marker. This allows repeated elimination.
-/
namespace Zakharov.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4} {q : Space p 4} {w h : ι → ZMod p}

theorem Eval.centered_zero (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 4) (ne : h ≠ 0) (S : Finset ι) (small : S.card ≤ 4)
    {d : ι → ZMod p} (center : ∀ b, ∑ i, d i * (read b (v i) - read b q) = 0)
    (outside : ∀ i, i ∉ S → d i = 0) : ∑ i, d i = 0 := by
  by_contra nz
  apply (show S.card < 5 by omega).not_ge
  apply hw.five hv fresh kill ne
  intro b c agree
  have he : (∑ i, d i) * (c - read b q) = 0 := by
    rw [sum_mul]
    refine (sum_congr rfl fun i _ => ?_).trans (center b)
    by_cases hi : i ∈ S
    · rw [agree i hi]
    rw [outside i hi,zero_mul,zero_mul]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left nz)).symm

theorem Eval.affine_independent (hw : Eval v q w) (hv : Hollow p v)
    (fresh : ∀ i, v i ≠ q) (kill : Kills v h 4) (ne : h ≠ 0)
    (S : Finset ι) (small : S.card ≤ 5) {d : ι → ZMod p}
    (mass : ∑ i, d i = 0) (linear : ∀ b, ∑ i, d i * read b (v i) = 0)
    (outside : ∀ i, i ∉ S → d i = 0) : ∀ i, d i = 0 := by
  induction S using Finset.induction_on generalizing d with
  | empty => exact fun i => outside i (notMem_empty i)
  | @insert j S hj ih =>
    rw [card_insert_of_notMem hj] at small
    let t (i) := w i / h i
    let u (i) := d i * (t i - t j)
    have off (i) (hi : i ∉ S) : u i = 0 := by
      by_cases e : i = j
      · simp [u,e]
      simp [u,outside i (by simp [e,hi])]
    have center (b) : ∑ i, u i * (read b (v i) - read b q) = 0 := by
      have full := full_support hv kill ne
      obtain ⟨c,a,act⟩ := (hw.sub kill (t j)).action hv kill full b
      have eq (i) : (t i - t j) * (read b (v i) - read b q) = c + read a (v i) := by
        apply mul_left_cancel₀ (full i)
        rw [act,←mul_assoc,mul_sub (h i),show h i * t i = w i by
          rw [mul_comm];exact div_mul_cancel₀ _ (full i),mul_comm (h i)]
      simp only [u,mul_assoc,eq,mul_add,sum_add_distrib,←sum_mul,mass,zero_mul,zero_add,linear]
    have mu := hw.centered_zero hv fresh kill ne S (by omega) center off
    have lin (b) : ∑ i, u i * read b (v i) = 0 := by
      simpa only [mul_sub,sum_sub_distrib,←sum_mul,mu,zero_mul,sub_zero] using center b
    have van := ih (by omega) mu lin off
    have zero (i) (e : i ≠ j) : d i = 0 := by
      have nt : t i ≠ t j := (hw.ratio_injective hv fresh kill ne).ne e
      exact (mul_eq_zero.mp (van i)).resolve_right (sub_ne_zero.mpr nt)
    intro i
    by_cases e : i = j
    · subst i
      rwa [sum_eq_single_of_mem j (mem_univ _) (fun k _ nk => zero k nk)] at mass
    exact zero i e

theorem Eval.affine_five (hw : Eval v q w) (hv : Hollow p v) (fresh : ∀ i, v i ≠ q)
    (kill : Kills v h 4) (ne : h ≠ 0) (S : Finset ι) (small : S.card ≤ 5)
    {d : ι → ZMod p} (kd : Kills v d 2) (outside : ∀ i, i ∉ S → d i = 0) :
    ∀ i, d i = 0 := by
  refine hw.affine_independent hv fresh kill ne S small ?_ ?_ outside
  · simpa [mon] using kd [] (by simp)
  intro b
  have hz (j : Fin 4) : ∑ i, d i * v i j = 0 := by simpa [mon] using kd [j] (by simp)
  simp only [read,mul_sum,mul_left_comm (d _) (b _)]
  rw [sum_comm]
  simp only [←mul_sum,hz,mul_zero,sum_const_zero]

assert_kernel_only Eval.centered_zero
assert_kernel_only Eval.affine_independent
assert_kernel_only Eval.affine_five
#print axioms Zakharov.Ratio.Eval.affine_five
end Zakharov.Ratio
