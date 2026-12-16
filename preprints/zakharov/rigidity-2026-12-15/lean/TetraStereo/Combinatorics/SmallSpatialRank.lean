import TetraStereo.Combinatorics.ShortLastFour

/-! # Recovering the three chart coordinates in the original row space

Pullback and independence give equality of the rational spans. The
bounded original rows control good reduction, so no bound on the
denominators of the chart parametrization is needed.
-/
namespace Zakharov.Last
open Short Submodule Finset
open scoped Classical
variable {p n : ℕ} {A : Matrix (Fin (3+1)) (Fin n) ℤ}
  {b : Fin 3 → Row (Fin n)} {Y : Configuration (Fin n) 3}

def chartRows (Y : Configuration (Fin n) 3) : Matrix (Fin (3+1)) (Fin n) ℤ :=
  Matrix.of fun j i => (Fin.cons 1 (Y i) : Fin (3+1) → ℤ) j

theorem chart_span (ha : Rows 126 A)
    (gen : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i)
    (pull : ∀ j, Generated Y (fun _ => True) (b j)) :
    integralRows A = integralRows (chartRows Y) := by
  have one : (fun _ : Fin n => (1:ℚ)) ∈ integralRows (chartRows Y) := by
    apply subset_span
    refine ⟨0,?_⟩
    funext i
    simp [Matrix.row,chartRows]
  have mem (j) : (fun i => (b j i : ℚ)) ∈ integralRows (chartRows Y) := by
    obtain ⟨m,c,hm,a,ha'⟩ := pull j
    apply (mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨Fin.cons ((c:ℚ) / m) (fun l => (a l:ℚ) / m),?_⟩
    funext i
    rw [Finset.sum_apply,Fin.sum_univ_succ]
    simp only [Pi.smul_apply,smul_eq_mul,
      Matrix.row,Matrix.map_apply,Int.coe_castRingHom,chartRows,Matrix.of_apply,
      Fin.cons_zero,Fin.cons_succ,Int.cast_one,mul_one,div_mul_eq_mul_div,← Finset.sum_div,
      ← add_div]
    apply (div_eq_iff (by exact_mod_cast hm : (m:ℚ) ≠ 0)).mpr
    rw [mul_comm _ (m:ℚ)]
    exact_mod_cast (ha' i trivial).symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j using Fin.cases with
    | zero => convert one using 1; funext i; simp [Matrix.row,ha.one]
    | succ j =>
      obtain ⟨c,a,e⟩ := gen j
      have ht := (integralRows (chartRows Y)).add_mem
        ((integralRows (chartRows Y)).smul_mem (c:ℚ) one)
        ((integralRows (chartRows Y)).sum_mem fun l (_ : l ∈ univ) =>
          (integralRows (chartRows Y)).smul_mem (a l:ℚ) (mem l))
      convert ht using 1
      funext i
      simp [Matrix.row,e,Finset.sum_apply]
  · unfold integralRows
    rw [finrank_span_eq_card ha.independent]
    exact finrank_range_le_card _

theorem chart_affine [Fact p.Prime] (hp : 2^1048576 < p) {X : Fin n → Fin 5 → ZMod p}
    (h : Root X A)
    (gen : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i)
    (pull : ∀ j, Generated Y (fun _ => True) (b j)) :
    ∀ l, Short.affine X (fun i => Y i l) := by
  intro l
  apply saturated_affine_prime h.1 (small_cost_prime hp (by decide)) h.2.2
  rw [chart_span h.1 gen pull]
  exact Submodule.subset_span ⟨l.succ,rfl⟩

theorem chart_independent [Fact p.Prime] (hp : 2^1048576 < p) (ha : Rows 126 A)
    (gen : ∀ j : Fin 3, ∃ c : ℤ, ∃ a : Fin 3 → ℤ, ∀ i, A j.succ i = c + ∑ l, a l * b l i)
    (pull : ∀ j, Generated Y (fun _ => True) (b j))
    (hb : ∀ i j, (Y i j).natAbs ≤ 4) :
    LinearIndependent (ZMod p) ((chartRows Y).map (Int.castRingHom (ZMod p))).row := by
  apply ShortMinors.independent_mod _ (fun _ => 4)
  · intro i j
    cases i using Fin.cases with
    | zero => change (1 : ℤ).natAbs ≤ 4; decide
    | succ l => exact hb j l
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin (3+1)) = Module.finrank ℚ (integralRows (chartRows Y))
    rw [← chart_span ha gen pull]
    exact (finrank_span_eq_card ha.independent).symm
  · refine lt_of_le_of_lt ?_ ((small_cost_prime_bound (by decide : 13 ≤ 1048576)).trans_lt hp)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    decide

assert_kernel_only chart_independent
assert_kernel_only chart_span
assert_kernel_only chart_affine
end Zakharov.Last
