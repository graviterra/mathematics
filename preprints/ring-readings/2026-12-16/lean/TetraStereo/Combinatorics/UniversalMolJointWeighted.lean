import TetraStereo.Combinatorics.UniversalMolJointAvoid

/-!
# An algebraic metric and one extra invariant in a single scalar

The weights are positive integers. Neither quadratic entries nor a
rational reference simplex are assumed. The field criterion quantifies
over all intermediate fields of the reals over the rationals.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
open HexagonStrip Lens.Transport
open IntermediateField

variable {I : Type}

variable [Fintype I]

theorem pool_in (D : I → I → ℝ) (w : I → ℕ) (F : IntermediateField ℚ ℝ)
    (h : ∀ i j, D i j ∈ F) : pool D w ∈ F :=
  F.sum_mem fun i _ => F.sum_mem fun j _ =>
    F.mul_mem (F.mul_mem (F.natCast_mem _) (F.natCast_mem _)) (h i j)

theorem weighted (n : ℕ) (D : I → I → ℝ) (m : Metric D n)
    (alg : ∀ i j, IsAlgebraic ℚ (D i j)) (v : ℝ) (av : IsAlgebraic ℚ v) :
    ∃ w : I → ℕ, (∀ i, 0 < w i) ∧ ∀ F : IntermediateField ℚ ℝ,
      v + pool D w ∈ F ↔ v ∈ F ∧ ∀ i j, D i j ∈ F := by
  classical
  let S := insert v (Set.range (fun ij : I × I => D ij.1 ij.2))
  let K := adjoin ℚ S
  haveI : Finite S := (Set.finite_range _).insert v |>.to_subtype
  haveI : FiniteDimensional ℚ K := finiteDimensional_adjoin (by
    rintro _ (rfl|⟨ij,rfl⟩)
    · exact av.isIntegral
    exact (alg _ _).isIntegral)
  haveI : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K
      (Field.exists_primitive_element ℚ K)
  letI := Fintype.ofFinite (IntermediateField ℚ K)
  let fields := Finset.univ.image (fun L : IntermediateField ℚ K => lift L)
  obtain ⟨w,pos,sep⟩ := avoid n D m v fields
  refine ⟨w,pos,fun F => ⟨fun h => ?_,fun ⟨hv,hd⟩ => F.add_mem hv (pool_in D w F hd)⟩⟩
  let G := adjoin ℚ {v + pool D w}
  have sub (L : IntermediateField ℚ ℝ) (hl : v + pool D w ∈ L) : G ≤ L :=
    adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hl)
  have small : G ≤ K := by
    apply sub
    apply K.add_mem (subset_adjoin ℚ S (Set.mem_insert v _))
    exact pool_in D w K (fun i j => subset_adjoin ℚ S (.inr ⟨(i,j),rfl⟩))
  have mem : G ∈ fields := Finset.mem_image.mpr
    ⟨restrict small,Finset.mem_univ _,lift_restrict small⟩
  have allD (i j : I) : D i j ∈ F := by
    apply sub F h
    by_contra miss
    exact sep G mem ⟨i,j,miss⟩ (mem_adjoin_simple_self ℚ _)
  exact ⟨by simpa using F.sub_mem h (pool_in D w F allD),allD⟩

theorem metric_only (n : ℕ) (D : I → I → ℝ) (m : Metric D n)
    (alg : ∀ i j, IsAlgebraic ℚ (D i j)) :
    ∃ w : I → ℕ, (∀ i, 0 < w i) ∧ ∀ F : IntermediateField ℚ ℝ,
      pool D w ∈ F ↔ ∀ i j, D i j ∈ F := by
  simpa using weighted n D m alg 0 isAlgebraic_zero

assert_kernel_only pool_in
assert_kernel_only weighted
assert_kernel_only metric_only
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
