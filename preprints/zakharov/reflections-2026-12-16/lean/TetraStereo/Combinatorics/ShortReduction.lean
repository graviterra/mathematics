import TetraStereo.Combinatorics.ShortTree

/-!
# Good reduction for a fixed integral configuration

A bound on the point coordinates suffices to reduce every integral affine
test, even on deficient supports. No size bound on the test values or on
the denominators of the original affine coefficients is needed.
-/

namespace Zakharov.Short

variable {ι I : Type} [Fintype ι] {n k d p H : ℕ} [Fact p.Prime]

/-- The full product of positive row bounds controls a basis extracted from
a possibly dependent matrix. -/
theorem span_reduce [Fintype I] (A : Matrix I ι ℤ) (B : I → ℕ)
    (hB : ∀ i, 1 ≤ B i) (hb : ∀ i j, (A i j).natAbs ≤ B i)
    (hp : (Fintype.card I).factorial * (∏ i, B i) < p)
    (r : ι → ℤ)
    (hr : (fun j => (r j : ℚ)) ∈ Submodule.span ℚ
      (Set.range (A.map (Int.castRingHom ℚ)).row)) :
    (fun j => (r j : ZMod p)) ∈ Submodule.span (ZMod p)
      (Set.range (A.map (Int.castRingHom (ZMod p))).row) := by
  classical
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' ℚ (A.map (Int.castRingHom ℚ)).row
  letI : Fintype κ := Fintype.ofInjective a ha
  have hprod : (∏ i, B (a i)) ≤ ∏ i, B i := by
    rw [← Finset.prod_image ha.injOn]
    exact Finset.prod_le_univ_prod_of_one_le' hB
  have hp' := (Nat.mul_le_mul (Nat.factorial_le (Fintype.card_le_of_injective a ha))
    hprod).trans_lt hp
  rw [← hsp] at hr
  apply Submodule.span_mono (Set.range_comp_subset_range a
    (A.map (Int.castRingHom (ZMod p))).row)
  exact ShortMinors.saturated_mod (A.submatrix a id) (B ∘ a)
    (fun i j => hb (a i) j) hli hp' r hr

private def homogeneous (X : Configuration ι d) : Matrix (Option (Fin d)) ι ℤ :=
  Matrix.of fun j i => j.elim 1 (X i)

omit [Fintype ι] in
private theorem affine_span {K : Type} [Field K] (X : Configuration ι d) (r : ι → ℤ) :
    affine (fun i j => (X i j : K)) r ↔
      (fun i => (r i : K)) ∈ Submodule.span K
        (Set.range ((homogeneous X).map (Int.castRingHom K)).row) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,u,h⟩
    refine ⟨fun j => j.elim c u, ?_⟩
    funext i
    simpa [Finset.sum_apply, Fintype.sum_option, homogeneous, Matrix.row] using (h i).symm
  · rintro ⟨v,hv⟩
    refine ⟨v none, fun j => v (some j), fun i => ?_⟩
    simpa [Finset.sum_apply, Fintype.sum_option, homogeneous, Matrix.row] using congrFun hv.symm i

/-- Each coordinate may have its own height. The homogeneous row costs one. -/
theorem affine_reduce_axes (X : Configuration ι d) (b : Fin d → ℕ)
    (hb : ∀ j, 1 ≤ b j) (hX : ∀ i j, (X i j).natAbs ≤ b j)
    (hp : (d+1).factorial * (∏ j, b j) < p) (r : ι → ℤ)
    (h : affine (fun i j => (X i j : ℚ)) r) : affine (reduce p X) r := by
  let B : Option (Fin d) → ℕ := fun j => j.elim 1 b
  apply (affine_span (K := ZMod p) X r).mpr
  refine span_reduce (homogeneous X) B ?_ ?_ ?_ r ((affine_span X r).mp h)
  · rintro (_|j)
    · exact le_rfl
    · exact hb j
  · rintro (_|j) i
    · exact le_rfl
    · exact hX i j
  · simpa [B,Fintype.prod_option] using hp

theorem affine_reduce (X : Configuration ι d) (hH : 1 ≤ H)
    (hX : ∀ i j, (X i j).natAbs ≤ H) (hp : (d+1).factorial * H^d < p)
    (r : ι → ℤ) (h : affine (fun i j => (X i j : ℚ)) r) : affine (reduce p X) r :=
  affine_reduce_axes X (fun _ => H) (fun _ => hH) hX (by simpa using hp) r h

/-- The same coordinate bounds hold on every child, without a loss in the cutoff. -/
theorem Tree.reduce_fit_axes (T : Tree n k ι) (X : Configuration ι d) (b : Fin d → ℕ)
    (hb : ∀ j, 1 ≤ b j) (hX : ∀ i j, (X i j).natAbs ≤ b j)
    (hp : (d+1).factorial * (∏ j, b j) < p)
    (h : T.fits (fun i j => (X i j : ℚ))) : T.fits (reduce p X) := by
  induction T with
  | node A _ _ _ below ih =>
    rw [Tree.fits] at h ⊢
    exact ⟨fun i => affine_reduce_axes X b hb hX hp (A.row i) (h.1 i),
      fun S => ih S (fun i => X i.val) (fun i => hX i.val) (h.2 S)⟩

theorem Tree.reduce_fit (T : Tree n k ι) (X : Configuration ι d) (hH : 1 ≤ H)
    (hX : ∀ i j, (X i j).natAbs ≤ H) (hp : (d+1).factorial * H^d < p)
    (h : T.fits (fun i j => (X i j : ℚ))) : T.fits (reduce p X) :=
  T.reduce_fit_axes X (fun _ => H) (fun _ => hH) hX (by simpa using hp) h

assert_kernel_only span_reduce
assert_kernel_only affine_reduce_axes
assert_kernel_only affine_reduce
assert_kernel_only Tree.reduce_fit_axes
assert_kernel_only Tree.reduce_fit
#print axioms Zakharov.Short.affine_reduce
#print axioms Zakharov.Short.Tree.reduce_fit

end Zakharov.Short
