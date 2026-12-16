import TetraStereo.KernelOnly
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Appending an independent affine row

Row zero remains constant. The new row uses the next indexed bound.
Realizing independent rows as affine functions on a fixed configuration
bounds their number by the dimension of the affine coefficient space.
-/

namespace Zakharov.ShortExtend

variable {ι : Type*} {t : ℕ}

/-- Append the separating row last, preserving every old row. -/
theorem append_last (A : Matrix (Fin (t+1)) ι ℤ) (B : ℕ → ℕ)
    (P : (ι → ℤ) → Prop) (r : ι → ℤ)
    (hq : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row)
    (hnew : (fun j => (r j : ℚ)) ∉ Submodule.span ℚ
      (Set.range (A.map (Int.castRingHom ℚ)).row))
    (h1 : ∀ j, A 0 j = 1)
    (hb : ∀ i : Fin t, ∀ j, (A i.succ j).natAbs ≤ B i.val)
    (hf : ∀ i, P (A.row i))
    (hnewB : ∀ j, (r j).natAbs ≤ B t) (hnewP : P r) :
    ∃ M : Matrix (Fin (t+2)) ι ℤ,
      LinearIndependent ℚ (M.map (Int.castRingHom ℚ)).row ∧
      (∀ j, M 0 j = 1) ∧
      (∀ i : Fin (t+1), ∀ j, (M i.succ j).natAbs ≤ B i.val) ∧
      (∀ i, P (M.row i)) ∧
      (∀ i : Fin (t+1), M.row i.castSucc = A.row i) ∧
      M.row (Fin.last (t+1)) = r := by
  let M : Matrix (Fin (t+2)) ι ℤ := Matrix.of (Fin.snoc A.row r)
  have ho (i : Fin (t+1)) : M.row i.castSucc = A.row i := by
    change (Fin.snoc A.row r : Fin (t+2) → ι → ℤ) i.castSucc = _
    rw [Fin.snoc_castSucc]
  have hn : M.row (Fin.last (t+1)) = r := by
    change (Fin.snoc A.row r : Fin (t+2) → ι → ℤ) (Fin.last (t+1)) = _
    rw [Fin.snoc_last]
  refine ⟨M, ?_, ?_, ?_, ?_, ho, hn⟩
  · have hi : Fin.init (M.map (Int.castRingHom ℚ)).row =
        (A.map (Int.castRingHom ℚ)).row := by
      funext i j
      exact congrArg (fun a : ι → ℤ => (a j : ℚ)) (ho i)
    have hl : (M.map (Int.castRingHom ℚ)).row (Fin.last (t+1)) =
        (fun j => (r j : ℚ)) := by
      funext j
      exact congrArg (fun a : ι → ℤ => (a j : ℚ)) hn
    rw [linearIndependent_fin_succ', hi, hl]
    exact ⟨hq, hnew⟩
  · intro j
    exact (congrFun (ho 0) j).trans (h1 j)
  · intro i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change (M.row (Fin.last (t+1)) j).natAbs ≤ B t
      rw [hn]
      exact hnewB j
    · change (M.row k.succ.castSucc j).natAbs ≤ B k.val
      rw [ho]
      exact hb k j
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [hn]
      exact hnewP
    · rw [ho]
      exact hf k

/-- The four invariants used by the short-row recursion. -/
theorem extend (A : Matrix (Fin (t+1)) ι ℤ) (B : ℕ → ℕ)
    (P : (ι → ℤ) → Prop) (r : ι → ℤ)
    (hq : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row)
    (hnew : (fun j => (r j : ℚ)) ∉ Submodule.span ℚ
      (Set.range (A.map (Int.castRingHom ℚ)).row))
    (h1 : ∀ j, A 0 j = 1)
    (hb : ∀ i : Fin t, ∀ j, (A i.succ j).natAbs ≤ B i.val)
    (hf : ∀ i, P (A.row i))
    (hnewB : ∀ j, (r j).natAbs ≤ B t) (hnewP : P r) :
    ∃ M : Matrix (Fin (t+2)) ι ℤ,
      LinearIndependent ℚ (M.map (Int.castRingHom ℚ)).row ∧
      (∀ j, M 0 j = 1) ∧
      (∀ i : Fin (t+1), ∀ j, (M i.succ j).natAbs ≤ B i.val) ∧
      (∀ i, P (M.row i)) := by
  obtain ⟨M, hM, hc, hB, hP, _⟩ := append_last A B P r hq hnew h1 hb hf hnewB hnewP
  exact ⟨M, hM, hc, hB, hP⟩

/-- Affine evaluation cannot realize more independent rows than coefficients. -/
theorem row_count {K : Type*} [Field K] {d : ℕ}
    (A : Matrix (Fin t) ι ℤ) (X : ι → Fin d → K)
    (hq : LinearIndependent K (A.map (Int.castRingHom K)).row)
    (hf : ∀ j, ∃ c : K, ∃ u : Fin d → K,
      ∀ i, (A j i : K) = c + ∑ k, u k * X i k) :
    t ≤ d+1 := by
  choose c u hu using hf
  let ev : (K × (Fin d → K)) →ₗ[K] (ι → K) :=
    { toFun := fun a i => a.1 + ∑ k, a.2 k * X i k
      map_add' := by
        intro a b
        funext i
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro a b
        funext i
        simp [mul_add, Finset.mul_sum, mul_assoc] }
  have he : ev ∘ (fun j => (c j, u j)) = (A.map (Int.castRingHom K)).row := by
    funext j i
    exact (hu j i).symm
  have hli : LinearIndependent K (fun j => (c j, u j)) :=
    LinearIndependent.of_comp ev (by rw [he]; exact hq)
  simpa [Module.finrank_fintype_fun_eq_card, Nat.add_comm] using hli.fintype_card_le_finrank

assert_kernel_only append_last
assert_kernel_only extend
assert_kernel_only row_count
#print axioms Zakharov.ShortExtend.extend
#print axioms Zakharov.ShortExtend.row_count

end Zakharov.ShortExtend
