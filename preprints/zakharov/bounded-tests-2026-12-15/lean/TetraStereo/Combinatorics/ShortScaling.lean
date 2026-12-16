import TetraStereo.Combinatorics.ShortTree

/-!
# Clearing a single denominator for the entire test tree

Every node uses the same rescaled points. The constant in each affine
function is unchanged and the linear coefficients are divided by the
scale factor. This works in any field for a nonzero scale factor.
-/

namespace Zakharov.Short
open Finset

variable {n k d : ℕ} {ι : Type} [Fintype ι] {K : Type} [Field K]

theorem Tree.scale (T : Tree n k ι) (X : ι → Fin d → K) (hf : T.fits X)
    {a : K} (ha : a ≠ 0) : T.fits (fun i j => a * X i j) := by
  induction T with
  | node A _ _ _ below ih =>
    rw [Tree.fits] at hf ⊢
    refine ⟨fun i => ?_,fun S => ih S (fun j => X j.val) (hf.2 S)⟩
    obtain ⟨c,u,hu⟩ := hf.1 i
    refine ⟨c,fun j => u j / a,fun j => ?_⟩
    rw [hu j]
    exact congrArg (c + ·) (sum_congr rfl fun l _ => by
      rw [← mul_assoc, div_mul_cancel₀ _ ha])

theorem Tree.scale_iff (T : Tree n k ι) (X : ι → Fin d → K)
    {a : K} (ha : a ≠ 0) : T.fits (fun i j => a * X i j) ↔ T.fits X := by
  refine ⟨fun hf => ?_,fun hf => T.scale X hf ha⟩
  simpa only [inv_mul_cancel_left₀ ha] using
    T.scale (fun i j => a * X i j) hf (inv_ne_zero ha)

/-- The common denominator is a positive natural number, even for
an empty coordinate set. -/
theorem Tree.clear (T : Tree n k ι) (X : ι → Fin d → ℚ) (hf : T.fits X) :
    ∃ (D : ℕ) (A : Configuration ι d), 0 < D ∧
      (∀ i j, (A i j : ℚ) = (D : ℚ) * X i j) ∧
      T.fits (fun i j => (A i j : ℚ)) ∧ UnitConfig A := by
  classical
  let den (s : ι × Fin d) := (X s.1 s.2).den
  let D := ∏ s, den s
  have hD : 0 < D := prod_pos fun _ _ => Rat.den_pos _
  have hd (i j) : (X i j).den ∣ D := dvd_prod_of_mem den (mem_univ (i,j))
  choose b hb using hd
  let A : Configuration ι d := fun i j => (b i j : ℤ) * (X i j).num
  have he (i j) : (A i j : ℚ) = D * X i j := by
    unfold A
    rw [hb i j, Nat.cast_mul, mul_comm ((X i j).den : ℚ), mul_assoc, Rat.den_mul_eq_num,
      Int.cast_mul, Int.cast_natCast]
  have fit : T.fits (fun i j => (A i j : ℚ)) := by
    rw [show (fun i j => (A i j : ℚ)) = (fun i j => (D : ℚ) * X i j)
      from funext fun i => funext (he i)]
    exact T.scale X hf (Nat.cast_ne_zero.mpr hD.ne')
  exact ⟨D,A,hD,he,fit,T.unit A fit⟩

theorem Tree.integer (T : Tree n k ι) (X : ι → Fin d → ℚ) (hf : T.fits X) :
    ∃ A : Configuration ι d, T.fits (fun i j => (A i j : ℚ)) ∧ UnitConfig A := by
  obtain ⟨_,A,_,_,h⟩ := T.clear X hf
  exact ⟨A,h⟩

assert_kernel_only Tree.scale
assert_kernel_only Tree.scale_iff
assert_kernel_only Tree.clear
assert_kernel_only Tree.integer
end Zakharov.Short
