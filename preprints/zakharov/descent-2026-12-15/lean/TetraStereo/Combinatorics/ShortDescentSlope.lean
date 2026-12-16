import TetraStereo.Combinatorics.ShortDescentAvoid

/-!
# Normalize a family of at most n + 1 directions in n variables

Pick a nonzero coefficient of a linear relation. Use all the other
vectors as generators, rescaling each by its coefficient when nonzero.
The chosen vector becomes proportional to a sum of some generators.
No general-position or independence hypothesis is needed.
-/
namespace Zakharov.Transport

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

theorem normalize_directions {n : ℕ} (D : Finset (Fin n → K)) (h : D.card ≤ n + 1) :
    ∃ U : Fin n → Fin n → K, ∀ u ∈ D, ∃ a : K, a ≠ 0 ∧
      ∃ b : Fin n → ZMod p, ∀ j, u j = a * ∑ i, algebraMap (ZMod p) K (b i) * U i j := by
  classical
  obtain ⟨e⟩ : Nonempty (D ↪ Fin (n + 1)) := Function.Embedding.nonempty_of_card_le
    (by simpa using h)
  let v := Function.extend e (fun u : D => u.val) 0
  have hd : ¬LinearIndependent K v := by
    intro hi
    have bad := hi.fintype_card_le_finrank
    simp [Module.finrank_fintype_fun_eq_card] at bad
  obtain ⟨z,hz,k,hk⟩ := Fintype.not_linearIndependent_iff.mp hd
  rw [Fin.sum_univ_succAbove _ k] at hz
  let t (i : Fin n) := z (k.succAbove i)
  let w (i : Fin n) := if t i = 0 then 1 else t i
  have hw (i) : w i ≠ 0 := by by_cases h : t i = 0 <;> simp [w,h]
  let U (i : Fin n) (j : Fin n) := w i * v (k.succAbove i) j
  refine ⟨U, fun u hu => ?_⟩
  have he : v (e ⟨u,hu⟩) = u := e.injective.extend_apply _ _ _
  by_cases heq : e ⟨u,hu⟩ = k
  · rw [heq] at he
    let b (i : Fin n) := if t i = 0 then (0 : ZMod p) else 1
    refine ⟨-(z k)⁻¹, neg_ne_zero.mpr (inv_ne_zero hk), b, fun j => ?_⟩
    have hs : ∑ i, algebraMap (ZMod p) K (b i) * U i j =
        ∑ i, z (k.succAbove i) * v (k.succAbove i) j := by
      apply Finset.sum_congr rfl
      intro i _
      change _ = t i * v (k.succAbove i) j
      by_cases ht : t i = 0 <;> simp [U, b, w, ht]
    have he' := congrFun hz j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply, he] at he'
    rw [hs, eq_neg_of_add_eq_zero_right he', neg_mul_neg, inv_mul_cancel_left₀ hk]
  · obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq heq
    rw [← hi] at he
    refine ⟨(w i)⁻¹, inv_ne_zero (hw i), fun l => if l = i then 1 else 0, fun j => ?_⟩
    simp [U, he, inv_mul_cancel_left₀ (hw i)]

theorem three_directions (D : Finset (Fin 2 → K)) (h : D.card ≤ 3) :
    ∃ U : Fin 2 → Fin 2 → K, ∀ u ∈ D, ∃ a : K, a ≠ 0 ∧
      ∃ b : Fin 2 → ZMod p, ∀ j, u j = a * ∑ i, algebraMap (ZMod p) K (b i) * U i j :=
  normalize_directions p D h

assert_kernel_only normalize_directions
assert_kernel_only three_directions
#print axioms Zakharov.Transport.three_directions
end Zakharov.Transport
