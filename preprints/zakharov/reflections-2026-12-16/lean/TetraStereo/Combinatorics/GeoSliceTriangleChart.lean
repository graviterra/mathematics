import TetraStereo.Combinatorics.GeoSliceTrianglePlane

/-!
# Fitting the two three-dimensional charts

The layer flip and the integral shear preserve rational recovery of
the input coordinates. Membership in either chart follows from its
defining inequalities.
-/
namespace Zakharov.Slice
open Family Finset Ten
open scoped Classical
variable {n : ℕ} {b : Fin 3 → Row (Fin n)} {x y z : Row (Fin n)}

set_option maxHeartbeats 800000 in
theorem simplex_site (i j k : ℤ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (mass : i + j + k ≤ 3) :
    ![i,j,k] ∈ model7 := by
  have test : ∀ a b c : Fin 4, a.val + b.val + c.val ≤ 3 →
      ![(a.val : ℤ),b.val,c.val] ∈ model7 := by decide +kernel
  simpa [Int.toNat_of_nonneg,hi,hj,hk] using
    test ⟨i.toNat,by omega⟩ ⟨j.toNat,by omega⟩ ⟨k.toNat,by omega⟩ (by simp; omega)

set_option maxHeartbeats 800000 in
theorem pyramid_site (i j k : ℤ)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (mass : i + j + 2 * k ≤ 4) :
    ![i,j,k] ∈ model9 := by
  have test : ∀ a b : Fin 5, ∀ c : Fin 3, a.val + b.val + 2 * c.val ≤ 4 →
      ![(a.val : ℤ),b.val,c.val] ∈ model9 := by decide +kernel
  simpa [Int.toNat_of_nonneg,hi,hj,hk] using
    test ⟨i.toNat,by omega⟩ ⟨j.toNat,by omega⟩ ⟨k.toNat,by omega⟩ (by simp; omega)

theorem chart (x y z : Row (Fin n))
    (back : ∀ l, Generated (fun i => ![x i,y i,z i]) (fun _ => True) (b l))
    (u v t : ℤ) (ht : t = 1 ∨ t = -1)
    (sites : Sites) (hs : sites ∈ models)
    (inside : ∀ i, ![shift x z u i,shift y z v i,1 + t * (z i - 1)] ∈ sites) :
    Covered (fun i l => b l i) := by
  refine ⟨sites,hs,_,inside,?_⟩
  intro l
  obtain ⟨m,c,hm,a,ha⟩ := back l
  let d := t * (a 2 - u * a 0 - v * a 1)
  refine ⟨m,c+a 2-d,hm,![a 0,a 1,d],fun i _ => ?_⟩
  change m * b l i = _
  have h := ha i trivial
  dsimp only at h
  rw [h]
  rcases ht with rfl|rfl <;>
    simp [Fin.sum_univ_succ,d,shift] <;> ring

theorem triangle_fit (x y z : Row (Fin n))
    (back : ∀ l, Generated (fun i => ![x i,y i,z i]) (fun _ => True) (b l))
    (u v : ℤ)
    (range : ∀ i, 0 ≤ z i ∧ z i ≤ 2)
    (nn : ∀ i, 0 ≤ shift x z u i ∧ 0 ≤ shift y z v i)
    (k : ℤ) (lo : 0 ≤ k) (hi : k ≤ 4) (neq : k ≠ 2)
    (lower : ∀ i, z i = 0 → shift x z u i + shift y z v i ≤ k)
    (mid : ∀ i, z i = 1 → shift x z u i + shift y z v i ≤ 2)
    (upper : ∀ i, z i = 2 → shift x z u i + shift y z v i ≤ 4 - k) :
    Covered (fun i l => b l i) := by
  have hs : model7 ∈ models := by decide +kernel
  have hp : model9 ∈ models := by decide +kernel
  have cases : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · refine chart x y z back u v (-1) (Or.inr rfl) _ hp (fun i => ?_)
    apply pyramid_site _ _ _ (nn i).1 (nn i).2
    all_goals have := range i; have := lower i; have := mid i; have := upper i; omega
  · refine chart x y z back u v (-1) (Or.inr rfl) _ hs (fun i => ?_)
    apply simplex_site _ _ _ (nn i).1 (nn i).2
    all_goals have := range i; have := lower i; have := mid i; have := upper i; omega
  · refine chart x y z back u v 1 (Or.inl rfl) _ hs (fun i => ?_)
    apply simplex_site _ _ _ (nn i).1 (nn i).2
    all_goals have := range i; have := lower i; have := mid i; have := upper i; omega
  · refine chart x y z back u v 1 (Or.inl rfl) _ hp (fun i => ?_)
    apply pyramid_site _ _ _ (nn i).1 (nn i).2
    all_goals have := range i; have := lower i; have := mid i; have := upper i; omega

assert_kernel_only triangle_fit
end Zakharov.Slice
