import TetraStereo.Combinatorics.ShortMinors
import Mathlib.Data.Real.Basic

/-!
# A boundary support drops rank

If a nonnegative probability vector cannot be replaced by a positive one
with the same test values, its occupied columns cannot span. We construct
the perturbation on the entire label set, then descend the vanishing
maximal minors to the integers and transfer the rank drop to every field.
-/

namespace Zakharov.ShortDrop

open Matrix Finset
variable {I ι J : Type*} [Fintype ι]

/-- The correcting vector may have negative entries. Only positive entries
constrain the size of a step in the negative direction. -/
private theorem step (w y : ι → ℝ)
    (hn : ∀ j, 0 ≤ w j) (hs : ∀ j, 0 < y j → 0 < w j) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, t * y j ≤ w j := by
  let U := univ.filter fun j => 0 < y j
  have hex : ∃ t : ℝ, 0 < t ∧ ∀ j ∈ U, t ≤ w j / y j := by
    by_cases hu : U.Nonempty
    · obtain ⟨k,hk,hm⟩ := exists_min_image U (fun j => w j / y j) hu
      have hp := (mem_filter.mp hk).2
      exact ⟨_, div_pos (hs k hp) hp, hm⟩
    · exact ⟨1, one_pos, fun j hj => (hu ⟨j, hj⟩).elim⟩
  obtain ⟨t,ht,hm⟩ := hex
  refine ⟨t,ht,fun j => ?_⟩
  by_cases hj : 0 < y j
  · exact (le_div_iff₀ hj).mp (hm j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hj)).trans (hn j)

/-- It suffices to reproduce the image of the all-ones vector using columns
of positive weight. The indexing of those columns need not be injective. -/
theorem perturb [Fintype J] (M : Matrix I ι ℝ) (w : ι → ℝ)
    (one : ∃ i, ∀ j, M i j = 1)
    (nonneg : ∀ j, 0 ≤ w j) (mass : ∑ j, w j = 1)
    (c : J → ι) (hc : ∀ i, 0 < w (c i)) (b : J → ℝ)
    (hb : (M.submatrix id c) *ᵥ b = M *ᵥ (1 : ι → ℝ)) :
    ∃ u : ι → ℝ, (∀ j, 0 < u j) ∧ (∑ j, u j = 1) ∧ M *ᵥ u = M *ᵥ w := by
  classical
  let y : ι → ℝ := fun j => ∑ i, if c i = j then b i else 0
  have hy : M *ᵥ y = M *ᵥ (1 : ι → ℝ) := by
    rw [← hb]
    funext i
    simp only [mulVec, dotProduct, y, Finset.mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp
  have hs (j) (hj : 0 < y j) : 0 < w j := by
    by_contra h
    have ne (i) : c i ≠ j := fun he => h (he ▸ hc i)
    simp [y, ne] at hj
  obtain ⟨t,ht,hm⟩ := step w y nonneg hs
  let u := w - t • y + t • (1 : ι → ℝ)
  have he : M *ᵥ u = M *ᵥ w := by
    dsimp [u]
    rw [mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, hy, sub_add_cancel]
  refine ⟨u, ?_, ?_, he⟩
  · intro j
    change 0 < w j - t * y j + t * 1
    rw [mul_one]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hm j)) ht
  · obtain ⟨i,hi⟩ := one
    simpa [mulVec, dotProduct, hi, mass] using congrFun he i

/-- No collection of occupied columns can span the output space. -/
theorem not_span [Fintype J] (M : Matrix I ι ℝ) (w : ι → ℝ)
    (one : ∃ i, ∀ j, M i j = 1)
    (nonneg : ∀ j, 0 ≤ w j) (mass : ∑ j, w j = 1)
    (blocked : ¬∃ u : ι → ℝ, (∀ j, 0 < u j) ∧ (∑ j, u j = 1) ∧ M *ᵥ u = M *ᵥ w)
    (c : J → ι) (hc : ∀ i, 0 < w (c i)) :
    Submodule.span ℝ (Set.range (M.submatrix id c).col) ≠ ⊤ := by
  intro h
  rw [← Matrix.range_mulVecLin] at h
  have mem : M *ᵥ (1 : ι → ℝ) ∈ LinearMap.range (M.submatrix id c).mulVecLin := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨b,hb⟩ := mem
  exact blocked (perturb M w one nonneg mass c hc b hb)

variable [Fintype I] [DecidableEq I]

/-- Every full-size minor on a blocked support is zero over the integers. -/
theorem minor_zero (A : Matrix I ι ℤ) (w : ι → ℝ)
    (one : ∃ i, ∀ j, A i j = 1)
    (nonneg : ∀ j, 0 ≤ w j) (mass : ∑ j, w j = 1)
    (blocked : ¬∃ u : ι → ℝ, (∀ j, 0 < u j) ∧ (∑ j, u j = 1) ∧
      (A.map (Int.castRingHom ℝ)).mulVec u = (A.map (Int.castRingHom ℝ)).mulVec w)
    (c : I → ι) (hc : ∀ i, 0 < w (c i)) :
    (A.submatrix id c).det = 0 := by
  by_contra hn
  let M := A.map (Int.castRingHom ℝ)
  let D := M.submatrix id c
  have hd : IsUnit D.det := by
    have he : ((A.submatrix id c).det : ℝ) = D.det := (Int.castRingHom ℝ).map_det _
    rw [← he]
    exact isUnit_iff_ne_zero.mpr (fun h => hn (Int.cast_eq_zero.mp h))
  obtain ⟨i,hi⟩ := one
  apply blocked
  apply perturb M w ⟨i, fun j => by simp [M,hi]⟩ nonneg mass c hc
    (D⁻¹ *ᵥ (M *ᵥ (1 : ι → ℝ)))
  change D *ᵥ (D⁻¹ *ᵥ _) = _
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv D hd, one_mulVec]

/-- The row dependence on any occupied sublist holds in all characteristics. -/
theorem dependent_on [Fintype J] {K : Type*} [Field K]
    (A : Matrix I ι ℤ) (w : ι → ℝ)
    (one : ∃ i, ∀ j, A i j = 1)
    (nonneg : ∀ j, 0 ≤ w j) (mass : ∑ j, w j = 1)
    (blocked : ¬∃ u : ι → ℝ, (∀ j, 0 < u j) ∧ (∑ j, u j = 1) ∧
      (A.map (Int.castRingHom ℝ)).mulVec u = (A.map (Int.castRingHom ℝ)).mulVec w)
    (f : J → ι) (hf : ∀ j, 0 < w (f j)) :
    ¬LinearIndependent K ((A.map (Int.castRingHom K)).submatrix id f).row := by
  intro h
  obtain ⟨c, _, hc⟩ := ShortMinors.exists_minor _ h
  have hd := minor_zero A w one nonneg mass blocked (f ∘ c) (fun i => hf _)
  have he : ((A.submatrix id (f ∘ c)).det : K) =
      (((A.map (Int.castRingHom K)).submatrix id f).submatrix id c).det :=
    (Int.castRingHom K).map_det _
  exact hc (he.symm.trans (by rw [hd, Int.cast_zero]))

assert_kernel_only perturb
assert_kernel_only not_span
assert_kernel_only minor_zero
assert_kernel_only dependent_on
#print axioms Zakharov.ShortDrop.minor_zero
#print axioms Zakharov.ShortDrop.dependent_on

end Zakharov.ShortDrop
