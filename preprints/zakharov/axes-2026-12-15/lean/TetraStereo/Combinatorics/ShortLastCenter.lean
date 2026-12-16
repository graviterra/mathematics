import TetraStereo.Combinatorics.ShortLastFour

/-! # Centers of affine flats across characteristics

Subtract a chosen basepoint on the support. Restriction followed by
reduction cannot increase the rank of the resulting integer matrix.
This avoids reducing any denominator of a parametrization of the flat.
-/
namespace Zakharov.Last
open Matrix Finset Submodule
open scoped Classical
variable {ι : Type} [Fintype ι] {p r k : ℕ}

theorem compress_rows [Fact p.Prime] (D : Matrix (Fin k) ι ℤ)
    (v : Fin r → ι → ℚ)
    (gen : ∀ j, (fun i => (D j i : ℚ)) ∈ span ℚ (Set.range v)) :
    ∃ z : Fin r → ι → ZMod p, ∀ j,
      (fun i => (D j i : ZMod p)) ∈ span (ZMod p) (Set.range z) := by
  let B := D.map (Int.castRingHom (ZMod p))
  obtain ⟨I,f,hf,hs,hi⟩ := exists_linearIndependent' (ZMod p) B.row
  letI : Fintype I := Fintype.ofInjective f hf
  have hind := ShortMinors.independent_of_mod (p:=p) (D.submatrix f id) hi
  have bound : Fintype.card I ≤ r := by
    rw [← finrank_span_eq_card hind]
    have sub : span ℚ (Set.range ((D.submatrix f id).map (Int.castRingHom ℚ)).row) ≤
        span ℚ (Set.range v) := by
      refine span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact gen (f i)
    exact (Submodule.finrank_mono sub).trans ((finrank_range_le_card v).trans (by simp))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin r) by simpa)
  let z := Function.extend e (B.row ∘ f) (fun _ => 0)
  have sub : span (ZMod p) (Set.range (B.row ∘ f)) ≤ span (ZMod p) (Set.range z) := by
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨e i,e.injective.extend_apply _ _ _⟩
  rw [hs] at sub
  exact ⟨z,fun j => sub (subset_span ⟨j,rfl⟩)⟩

omit [Fintype ι] in
theorem centered (o : ι) (x : ι → ℤ) (v : Fin r → ι → ℤ)
    (h : Generated (fun i j => v j i) (fun _ => True) x) :
    (fun i => ((x i - x o : ℤ) : ℚ)) ∈
      span ℚ (Set.range (fun j i => (v j i : ℚ) - v j o)) := by
  obtain ⟨m,c,hm,a,ha⟩ := h
  apply (mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨fun j => (a j : ℚ) / m,?_⟩
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,← Finset.sum_div]
  apply (div_eq_iff (by exact_mod_cast hm : (m:ℚ) ≠ 0)).mpr
  have eq : ∑ j, a j * (v j i - v j o) = (x i - x o) * m := by
    rw [mul_comm, mul_sub,ha i trivial,ha o trivial]
    simp [mul_sub,Finset.sum_sub_distrib]
  exact_mod_cast eq

theorem axis_rows [Fact p.Prime] (o : ι) (x : Fin k → ι → ℤ)
    (v : Fin r → ι → ℤ) (h : ∀ j, Generated (fun i l => v l i) (fun _ => True) (x j)) :
    ∃ z : Fin r → ι → ZMod p, ∀ j, ∃ a : Fin r → ZMod p, ∀ i,
      (x j i : ZMod p) = x j o + ∑ l, a l * z l i := by
  let D := Matrix.of (fun j i => x j i - x j o)
  obtain ⟨z,hz⟩ := compress_rows (p:=p) D _ (fun j => centered o (x j) v (h j))
  refine ⟨z,fun j => ?_⟩
  obtain ⟨a,ha⟩ := (mem_span_range_iff_exists_fun (ZMod p)).mp (hz j)
  refine ⟨a,fun i => ?_⟩
  have eq := congrFun ha i
  simp only [D,of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub] at eq
  rw [eq,add_sub_cancel]

assert_kernel_only compress_rows
assert_kernel_only centered
assert_kernel_only axis_rows
end Zakharov.Last
