import TetraStereo.Combinatorics.ShortParityCubePoints

/-!
# No affine embedding of this lift into any ternary cube

Two pairs of differences recover the transverse unit vectors integrally.
On the fiber over the positive third axis the same directions occur with
length four. An integer reading of width at most two must kill both.
-/
namespace Zakharov.ParityCube

private theorem kill {x : ℚ} (n a b : ℤ) (hn : (n : ℚ) = x)
    (hab : (a : ℚ) - b = 4 * x) (ha : a.natAbs ≤ 1) (hb : b.natAbs ≤ 1) : x = 0 := by
  rw [← hn] at hab ⊢
  have h : a - b = 4 * n := by exact_mod_cast hab
  have hn' : n = 0 := by omega
  simp [hn']

theorem no_transverse (t : I → ℤ) (ht : ∀ i, (t i).natAbs ≤ 1) (c : ℚ) (w : Fin 5 → ℚ)
    (eq : ∀ i, (t i : ℚ) = c + ∑ j, w j * (X i j : ℚ)) :
    w 0 = 0 ∧ w 1 = 0 := by
  have axis (j : Fin 5) (p q r s z : I)
      (unit : ∀ k, X p k - X q k + X r k - X s k = if k = j then 1 else 0)
      (four : ∀ k, X (10,0) k - X z k = if k = j then 4 else 0) : w j = 0 := by
    apply kill (t p - t q + t r - t s) _ _ _ _ (ht (10,0)) (ht z)
    · push_cast
      rw [eq,eq,eq,eq,add_sub_add_left_eq_sub,add_comm c,← add_assoc,add_comm c,
        add_sub_add_right_eq_sub,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub,← mul_add,← mul_sub,← Int.cast_sub,← Int.cast_add,← Int.cast_sub,unit]
      simp
    · rw [eq,eq,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
      simp_rw [← mul_sub,← Int.cast_sub,four]
      simp [mul_comm]
  exact ⟨axis 0 (13,0) (8,0) (0,0) (5,1) (10,1) (by decide) (by decide),
    axis 1 (12,0) (9,0) (0,0) (6,2) (10,2) (by decide) (by decide)⟩

theorem no_embedding {d : ℕ} (Y : I → Fin d → ℤ) (hy : ∀ i j, (Y i j).natAbs ≤ 1)
    (aff : ∀ j, ∃ c : ℚ, ∃ w : Fin 5 → ℚ,
      ∀ i, (Y i j : ℚ) = c + ∑ k, w k * (X i k : ℚ)) :
    ¬ Function.Injective Y := by
  intro hi
  apply (show ((0,0) : I) ≠ (0,1) by decide)
  apply hi
  funext j
  obtain ⟨c,w,eq⟩ := aff j
  obtain ⟨hx,hy'⟩ := no_transverse (fun i => Y i j) (fun i => hy i j) c w eq
  apply Int.cast_injective (α := ℚ)
  rw [eq,eq]
  simp [Fin.sum_univ_succ,X,hx,hy',a,b,ParityCube.c,pos]

assert_kernel_only no_transverse
assert_kernel_only no_embedding
end Zakharov.ParityCube
