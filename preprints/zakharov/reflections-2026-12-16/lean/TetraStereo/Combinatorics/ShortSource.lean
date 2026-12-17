import TetraStereo.Combinatorics.ShortRows
import TetraStereo.Combinatorics.ShortWeights
import TetraStereo.Combinatorics.ShortRational

/-!
# Bounded certificates on a nontrivial support

All row and minor bounds depend only on the label cap n and the
number of rows so far. No height bound on the source points is used.
-/

namespace Zakharov.Short
open Matrix ShortMinors EmptySimplexPacking
variable {ι : Type} [Fintype ι] {d n t p : ℕ}

/-- Integral testing is on the rational saturation, including rows that
may be much larger than those in the matrix. -/
def integral (A : Matrix (Fin (t+1)) ι ℤ) (w : ι → ℝ) : Prop :=
  ∀ r : ι → ℤ, (fun j => (r j : ℚ)) ∈ Submodule.span ℚ
    (Set.range (A.map (Int.castRingHom ℚ)).row) →
    ∃ k : ℤ, ∑ j, w j * (r j : ℝ) = (k : ℝ)

omit [Fintype ι] in
theorem real_span (A : Matrix (Fin (t+1)) ι ℤ) (r : ι → ℤ)
    (hr : (fun j => (r j : ℚ)) ∈ Submodule.span ℚ
      (Set.range (A.map (Int.castRingHom ℚ)).row)) :
    (fun j => (r j : ℝ)) ∈ Submodule.span ℝ
      (Set.range (A.map (Int.castRingHom ℝ)).row) := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hr
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
  refine ⟨fun i => (c i : ℝ),?_⟩
  funext j
  have hj := congrFun hc j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row,Matrix.map_apply,
    Int.coe_castRingHom] at hj ⊢
  exact_mod_cast hj

theorem real_rank {A : Matrix (Fin (t+1)) ι ℤ} (h : Rows n A) :
    Submodule.span ℝ (Set.range (A.map (Int.castRingHom ℝ)).col) = ⊤ := by
  obtain ⟨c,_,hc⟩ := exists_minor _ h.independent
  have cast (K : Type) [Field K] : ((A.submatrix id c).det : K) =
      ((A.map (Int.castRingHom K)).submatrix id c).det := (Int.castRingHom K).map_det _
  have nz : (A.submatrix id c).det ≠ 0 := by
    intro heq
    apply hc
    rw [← cast ℚ,heq,Int.cast_zero]
  have hi : LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).row := by
    apply independent_of_minor _ c
    rw [← cast ℝ]
    exact Int.cast_ne_zero.mpr nz
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_cols, hi.rank_matrix, Module.finrank_fintype_fun_eq_card]

theorem uniform [Nonempty ι] {A : Matrix (Fin (t+1)) ι ℤ} (h : Rows n A)
    (ht : ¬ terminal A) :
    ∃ w : ι → ℝ, (∑ j, w j = 1) ∧
      (∀ j, 1 ≤ (Fintype.card ι : ℝ) * cost n t * w j) ∧ integral A w := by
  obtain ⟨θ,hpos,hm,hint⟩ := not_not.mp ht
  have hrow (i : Fin (t+1)) : ∃ k : ℤ, ∑ j, θ j * (A i j : ℝ) = (k : ℝ) :=
    hint (A.row i) (Submodule.subset_span ⟨i,rfl⟩)
  choose b hb using hrow
  have rhs : (A.map (Int.castRingHom ℝ)).mulVec θ = fun i => (b i : ℝ) := by
    funext i
    rw [mulVec, dotProduct_comm]
    exact hb i
  obtain ⟨w,hw,hw',hw''⟩ := ShortWeights.uniform A θ (cost n t) ⟨0,h.one⟩
    (real_rank h) h.minors hpos hm ⟨b,rhs⟩
  refine ⟨w,hw,hw',fun r hr => ?_⟩
  have e := hw'' _ (real_span A r hr)
  rw [dotProduct_comm, dotProduct_comm _ θ] at e
  rw [show ∑ j, w j * (r j : ℝ) = ∑ j, θ j * (r j : ℝ) from e]
  exact hint r hr

variable [Nontrivial ι]

private theorem improve {P : (ι → ℤ) → Prop}
    (separate : ∀ t : ℕ, ∀ w : ι → ℝ, (∀ j, 1 ≤ (Fintype.card ι : ℝ) * cost n t * w j) →
      (∑ j, w j = 1) →
      ∃ r : ι → ℤ, (∀ j, |r j| ≤ (cap n t : ℤ)) ∧ P r ∧
        ¬∃ k : ℤ, ∑ j, w j * (r j : ℝ) = (k : ℝ)) : improves n P := by
  intro t A h ht
  obtain ⟨w,hm,hpos,hw⟩ := uniform h ht
  obtain ⟨r,hr,hP,hne⟩ := separate t w hpos hm
  refine ⟨r,fun j => ?_,hP,fun hin => hne (hw r hin)⟩
  have hj := hr j
  rw [Int.abs_eq_natAbs] at hj
  exact Int.ofNat_le.mp hj

theorem prime_test [Fact p.Prime] {X : ι → Fin d → ZMod p}
    (h : Hollow p X) (hn : Fintype.card ι ≤ n) (hp : cost n (d+1) < p) :
    test n d (affine X) := by
  apply prime_test_of_step X _ hp
  exact improve fun t _ hpos hm =>
    prime_row h hn (cost_pos (Fintype.card_pos.trans_le hn) t) hpos hm

theorem rational_test {X : Configuration ι d} (h : UnitConfig X) (hn : Fintype.card ι ≤ n) :
    test n d (affine (fun i j => (X i j : ℚ))) := by
  apply rational_test_of_step
  refine improve fun t w hpos hm => short_rational X h w (cap n t) ?_
  intro p _ hp
  exact prime_row hp hn (cost_pos (Fintype.card_pos.trans_le hn) t) hpos hm

assert_kernel_only uniform
assert_kernel_only prime_test
assert_kernel_only rational_test
#print axioms Zakharov.Short.prime_test
#print axioms Zakharov.Short.rational_test
end Zakharov.Short
