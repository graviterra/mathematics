import TetraStereo.KernelOnly
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Integral

/-!
# A common algebraic integer for finitely many coordinates

All coordinates and coefficients of a finite system can be written using
one algebraic integer and one nonzero integer denominator. The same prime
and the same choice of root can then specialize every equation.
-/

namespace Zakharov.Short

open Polynomial IntermediateField
open scoped Classical

variable {K ι : Type} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] [Fintype ι]

private theorem generator (x : ι → K) :
    ∃ z : K, ∀ i, x i ∈ Algebra.adjoin ℚ {z} := by
  let E := IntermediateField.adjoin ℚ (Set.range x)
  haveI : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin (S := Set.range x)
      (fun y _ => Algebra.IsIntegral.isIntegral y)
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ E
  have htop : Algebra.adjoin ℚ {a} = ⊤ :=
    (adjoin_eq_top_iff_of_isAlgebraic (fun y _ => Algebra.IsAlgebraic.isAlgebraic y)).mp ha
  refine ⟨E.val a, fun i => ?_⟩
  let y : E := ⟨x i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  have hy : y ∈ Algebra.adjoin ℚ {a} := by rw [htop]; exact Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy ⊢
  obtain ⟨f, hf⟩ := hy
  exact ⟨f, (aeval_algHom_apply E.val a f).trans (congrArg E.val hf)⟩

private theorem integral_generator (x : ι → K) :
    ∃ θ : K, IsIntegral ℤ θ ∧ ∀ i, x i ∈ Algebra.adjoin ℚ {θ} := by
  obtain ⟨z, hz⟩ := generator x
  have halg := (IsFractionRing.isAlgebraic_iff ℤ ℚ K (x := z)).mpr
    (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨n, hn, hθ⟩ := halg.exists_integral_multiple
  let S := Algebra.adjoin ℚ {n • z}
  have hmem : n • z ∈ S := Algebra.subset_adjoin rfl
  have hq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hzS : z ∈ S := by
    have h := S.smul_mem hmem (n : ℚ)⁻¹
    rw [← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ hq] at h
    exact h
  exact ⟨_, hθ, fun i => Algebra.adjoin_le (Set.singleton_subset_iff.mpr hzS) (hz i)⟩

omit [Algebra.IsAlgebraic ℚ K] in
private theorem clear_poly (θ : K) (f : ℚ[X]) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ g : ℤ[X], (d : K) * aeval θ f = aeval θ g := by
  obtain ⟨d, hd⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors ℤ) f
  refine ⟨d, nonZeroDivisors.coe_ne_zero d,
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) f, ?_⟩
  rw [← aeval_map_algebraMap ℚ θ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) f),
    hd, map_zsmul, zsmul_eq_mul]

/-- A finite family of algebraic numbers admits a common integral generator and denominator. -/
theorem primitive (x : ι → K) :
    ∃ (θ : K) (D : ℤ) (g : ι → ℤ[X]), IsIntegral ℤ θ ∧ D ≠ 0 ∧
      ∀ i, (D : K) * x i = aeval θ (g i) := by
  obtain ⟨θ, hθ, hx⟩ := integral_generator x
  have he (i : ι) : ∃ d : ℤ, d ≠ 0 ∧ ∃ g : ℤ[X], (d : K) * x i = aeval θ g := by
    have hi := hx i
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hi
    obtain ⟨f, hf⟩ := hi
    rw [← hf]
    exact clear_poly θ f
  choose d hd g hg using he
  refine ⟨θ, ∏ i, d i, fun i => (∏ j ∈ Finset.univ.erase i, d j) • g i,
    hθ, Finset.prod_ne_zero_iff.mpr (fun i _ => hd i), fun i => ?_⟩
  rw [← Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i), Int.cast_mul,
    mul_assoc, hg, map_zsmul, zsmul_eq_mul]

assert_kernel_only primitive

end Zakharov.Short
