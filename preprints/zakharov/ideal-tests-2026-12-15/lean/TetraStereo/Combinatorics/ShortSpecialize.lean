import TetraStereo.Combinatorics.ShortIdeal
import TetraStereo.Combinatorics.ShortReductionGraph
import TetraStereo.Combinatorics.ShortBoundary

/-!
# Algebraic points specialize together

The same reduction must handle all points and all affine coefficients.
A sheet survives at arbitrarily large primes. Stabilization is needed
only for the conclusion about the maximum over the rationals.
-/

namespace Zakharov.Short
open scoped Classical
variable {K L : Type} [Field K] {m d : ℕ}

theorem specialize_sheet [Fintype L] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    {D : Sheet L} {X : L → Fin d → K} (h : matchesSheet X D) (M : ℕ) :
    ∃ p : ℕ, ∃ pr : p.Prime, M < p ∧
      letI : Fact p.Prime := ⟨pr⟩
      ∃ Y : L → Fin d → ZMod p, matchesSheet Y D := by
  have ha : ∀ R : ↥D, ∃ c : K, ∃ u : Fin d → K,
      ∀ y ∈ R.val, (y.2 : K) = c + ∑ j, u j * X y.1 j :=
    fun R => h R.val R.property
  choose c u hu using ha
  let x : SheetVar d D → K
    | .inl (i,j) => X i j
    | .inr (R,none) => c R
    | .inr (R,some j) => u R j
  obtain ⟨p,pr,hp,r,y,hy⟩ := specialize x M
  refine ⟨p,pr,hp,fun i j => y (.inl (i,j)),?_⟩
  intro R hR
  let a : ↥D := ⟨R,hR⟩
  refine ⟨y (.inr (a,none)),fun j => y (.inr (a,some j)),?_⟩
  intro z hz
  apply r.unique (r.cast z.2)
  rw [hu a z hz]
  exact r.add (hy (.inr (a,none))) (r.sum fun j =>
    r.mul (hy (.inr (a,some j))) (hy (.inl (z.1,j))))

theorem feasible_sheet :
    feasible K m ↔ ∃ D ∈ catalogue 126 5 (Fin m),
      ∃ X : Fin m → Fin 5 → K, matchesSheet X D := by
  simp only [feasible,matchesSheet,match_iff]

/-- The upper bound uses the established qualitative theorem as input. -/
theorem algebraic_upper [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] (stable : Stabilizes 5)
    (lo : 2 ≤ m) (hi : m ≤ 126) (h : feasible K m) : m ≤ Zakharov.L 5 := by
  obtain ⟨M,hM⟩ := stable
  obtain ⟨D,hD,X,hX⟩ := feasible_sheet.mp h
  obtain ⟨p,pr,hp,Y,hY⟩ := specialize_sheet hX (max M (2^12074))
  letI : Fact p.Prime := ⟨pr⟩
  rw [← hM p ((le_max_left _ _).trans hp.le) pr]
  exact (finite_field_iff ((le_max_right _ _).trans_lt hp) lo hi).mpr
    (feasible_sheet.mpr ⟨D,hD,Y,hY⟩)

/-- Rational witnesses extend without changing the chosen sheet. -/
theorem extend_field (K : Type) [Field K] [Algebra ℚ K] (h : feasible ℚ m) :
    feasible K m := by
  obtain ⟨D,hD,X,hX⟩ := feasible_sheet.mp h
  refine feasible_sheet.mpr ⟨D,hD,fun i j => algebraMap ℚ K (X i j),?_⟩
  intro R hR
  obtain ⟨c,u,hu⟩ := hX R hR
  refine ⟨algebraMap ℚ K c,fun j => algebraMap ℚ K (u j),?_⟩
  intro y hy
  simpa only [map_intCast,map_add,map_sum,map_mul] using congrArg (algebraMap ℚ K) (hu y hy)

theorem algebraic_iff [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (stable : Stabilizes 5) (lo : 2 ≤ m) (hi : m ≤ 126) :
    feasible K m ↔ feasible ℚ m :=
  ⟨fun h => (lattice_iff lo hi).mp (algebraic_upper stable lo hi h),extend_field K⟩

theorem feasible_ideal :
    feasible (AlgebraicClosure ℚ) m ↔
    ∃ D ∈ catalogue 126 5 (Fin m), 1 ∉ sheetIdeal 5 D := by
  simp only [feasible_sheet,sheet_ideal]

assert_kernel_only specialize_sheet
assert_kernel_only algebraic_upper
assert_kernel_only algebraic_iff
assert_kernel_only feasible_ideal

end Zakharov.Short
