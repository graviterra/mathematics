import TetraStereo.KernelOnly
import TetraStereo.Combinatorics.ShortMinors
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Short integral solutions avoiding finitely many hyperplanes

To separate a linear form from the rows of an integer matrix, append that
form as a row and choose a maximal minor containing it. The corresponding
column of the adjugate has a bound independent of the appended row. Adding
a small multiple of one such vector at a time avoids all the forms.
-/

namespace Zakharov.SmallLinear
open Matrix Finset
variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G] {H : ℕ}

theorem orthogonal {K : Type} [Field K] {A : I → J → K} (x : J → K)
    (hx : ∀ i, A i ⬝ᵥ x = 0) {w : J → K}
    (hw : w ∈ Submodule.span K (Set.range A)) : w ⬝ᵥ x = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
  rw [sum_dotProduct]
  exact sum_eq_zero fun i _ => by rw [smul_dotProduct,hx i,smul_zero]

private theorem extend_dot {c : I → J} (hc : Function.Injective c) (v : I → ℤ) (a : J → ℤ) :
    a ⬝ᵥ Function.extend c v 0 = ∑ i, a (c i) * v i := by
  classical
  unfold dotProduct
  rw [← sum_subset (subset_univ (univ.image c)) (f := fun j => a j * Function.extend c v 0 j)
    (fun j _ hj => ?_),sum_image hc.injOn]
  · simp only [hc.extend_apply]
  · simp only [Function.extend_apply' (f := c) v (0 : J → ℤ) j (by simpa using hj),Pi.zero_apply,mul_zero]

/-- An independent matrix of equations, augmented with one separating test. -/
private theorem cofactor (A : Matrix (Option I) J ℤ) (hH : 1 ≤ H)
    (ha : ∀ i j, (A (some i) j).natAbs ≤ H)
    (hli : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row) :
    ∃ y : J → ℤ, (∀ i, A.row (some i) ⬝ᵥ y = 0) ∧ A.row none ⬝ᵥ y ≠ 0 ∧
      ∀ j, (y j).natAbs ≤ (Fintype.card J).factorial * H ^ Fintype.card J := by
  classical
  obtain ⟨c,hc,hd⟩ := ShortMinors.exists_minor _ hli
  let B := A.submatrix id c
  let v := fun i => B.adjugate i none
  have hd' : B.det ≠ 0 := by
    have he : (B.det : ℚ) = ((A.map (Int.castRingHom ℚ)).submatrix id c).det :=
      (Int.castRingHom ℚ).map_det _
    exact fun hz => hd (he.symm.trans (by rw [hz,Int.cast_zero]))
  have hv (i : Option I) : A.row i ⬝ᵥ Function.extend c v 0 =
      B.det * (if i = none then 1 else 0) := by
    rw [extend_dot hc]
    change (B * B.adjugate) i none = _
    rw [mul_adjugate,Pi.smul_apply,Pi.smul_apply,one_apply,smul_eq_mul]
  refine ⟨Function.extend c v 0,fun i => by simp [hv],by simpa [hv] using hd',?_⟩
  intro j
  by_cases hj : ∃ i, c i = j
  · obtain ⟨i,rfl⟩ := hj
    rw [hc.extend_apply]
    let C := B.updateRow none (Pi.single i 1)
    have hb : ∀ k l, (C k l).natAbs ≤ H := by
      rintro (_|k) l
      · simp [C,Pi.single_apply]
        split <;> simp [hH]
      · exact ha k (c l)
    have h := ShortMinors.minor_bound C (fun _ => H) hb id
    have hc' := Fintype.card_le_of_injective _ hc
    change (B.adjugate i none).natAbs ≤ _
    rw [adjugate_apply]
    apply le_trans _ (Nat.mul_le_mul (Nat.factorial_le hc') (Nat.pow_le_pow_right hH hc'))
    simpa [C] using h
  · rw [Function.extend_apply' (f := c) v (0 : J → ℤ) j hj,Pi.zero_apply]
    exact Nat.zero_le _

theorem separate_of_notMem (A : Matrix I J ℤ) (g : J → ℤ)
    (hH : 1 ≤ H) (hA : ∀ i j, (A i j).natAbs ≤ H)
    (hg : (fun j => (g j : ℚ)) ∉ Submodule.span ℚ
      (Set.range (A.map (Int.castRingHom ℚ)).row)) :
    ∃ y : J → ℤ, (∀ i, A.row i ⬝ᵥ y = 0) ∧ g ⬝ᵥ y ≠ 0 ∧
      ∀ j, (y j).natAbs ≤ (Fintype.card J).factorial * H ^ Fintype.card J := by
  classical
  let Q := A.map (Int.castRingHom ℚ)
  obtain ⟨κ,a,ha,hsp,hli⟩ := exists_linearIndependent' ℚ Q.row
  letI : Fintype κ := Fintype.ofInjective a ha
  let B : Matrix (Option κ) J ℤ := Matrix.of fun i => Option.casesOn' i g (A.row ∘ a)
  have hli' : LinearIndependent ℚ (B.map (Int.castRingHom ℚ)).row := by
    apply linearIndependent_option.mpr
    refine ⟨hli,?_⟩
    change (fun j => (g j : ℚ)) ∉ Submodule.span ℚ (Set.range (Q.row ∘ a))
    rw [hsp]
    exact hg
  obtain ⟨y,hy,hn,hb⟩ := cofactor B hH (fun i => hA (a i)) hli'
  refine ⟨y,fun i => ?_,hn,hb⟩
  have hspan : Q.row i ∈ Submodule.span ℚ (Set.range (Q.row ∘ a)) := by
    rw [hsp]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hz (k : κ) : (Q.row ∘ a) k ⬝ᵥ (fun j => (y j : ℚ)) = 0 := by
    have hk : ∑ j, A (a k) j * y j = 0 := hy k
    change ∑ j, (A (a k) j : ℚ) * (y j : ℚ) = 0
    exact_mod_cast hk
  have he : ∑ j, (A i j : ℚ) * (y j : ℚ) = 0 := orthogonal _ hz hspan
  change ∑ j, A i j * y j = 0
  exact_mod_cast he

theorem separate (A : Matrix I J ℤ) (g : J → ℤ)
    (hH : 1 ≤ H) (hA : ∀ i j, (A i j).natAbs ≤ H) (x : J → ℚ)
    (hx : ∀ i, ∑ j, (A i j : ℚ) * x j = 0) (hg : ∑ j, (g j : ℚ) * x j ≠ 0) :
    ∃ y : J → ℤ, (∀ i, A.row i ⬝ᵥ y = 0) ∧ g ⬝ᵥ y ≠ 0 ∧
      ∀ j, (y j).natAbs ≤ (Fintype.card J).factorial * H ^ Fintype.card J :=
  separate_of_notMem A g hH hA fun h => hg (orthogonal x hx h)

assert_kernel_only separate_of_notMem
assert_kernel_only separate

/-- One forbidden coefficient per guard suffices to cover every failure. -/
private theorem avoid (u v : G → ℤ) :
    ∃ k : Fin (Fintype.card G + 1), ∀ a, u a ≠ 0 ∨ v a ≠ 0 →
      u a + (k.val : ℤ) * v a ≠ 0 := by
  classical
  by_contra! h
  choose f hf he using h
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have e := he a
  rw [eq] at e
  have nv : v (f b) ≠ 0 := by
    intro hz
    have hu : u (f b) = 0 := by simpa [hz] using e
    exact (hf b).elim (fun l => l hu) (fun l => l hz)
  have ee : (a.val : ℤ) * v (f b) = (b.val : ℤ) * v (f b) :=
    add_left_cancel (e.trans (he b).symm)
  exact ne (Fin.ext (Int.ofNat_inj.mp (mul_right_cancel₀ nv ee)))

omit [Fintype I] in
/-- Combining witnesses for separate guards takes coefficients bounded
by the number of guards and at most one correction per guard. -/
theorem combine (A : Matrix I J ℤ) (g : G → J → ℤ) (B : ℕ)
    (hsep : ∀ a, ∃ z : J → ℤ, (∀ i, A.row i ⬝ᵥ z = 0) ∧ g a ⬝ᵥ z ≠ 0 ∧
      ∀ j, (z j).natAbs ≤ B)
    (s : Finset G) :
    ∃ y : J → ℤ, (∀ i, A.row i ⬝ᵥ y = 0) ∧ (∀ a ∈ s, g a ⬝ᵥ y ≠ 0) ∧
      ∀ j, (y j).natAbs ≤ s.card * Fintype.card G * B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun i => dotProduct_zero _, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨y,hy,hs,hb⟩ := ih
    obtain ⟨z,hz,hn,hc⟩ := hsep a
    obtain ⟨k,hk⟩ := avoid (fun b => g b ⬝ᵥ y) (fun b => g b ⬝ᵥ z)
    refine ⟨y + (k.val : ℤ) • z,?_,?_,?_⟩
    · intro i
      rw [dotProduct_add,dotProduct_smul,hy,hz,smul_zero,add_zero]
    · intro b h
      rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
      apply hk b
      rcases mem_insert.mp h with rfl|h
      · exact Or.inr hn
      · exact Or.inl (hs b h)
    · intro j
      rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,card_insert_of_notMem ha,
        Nat.succ_mul,add_mul]
      apply (Int.natAbs_add_le _ _).trans
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.add_le_add (hb j) (Nat.mul_le_mul (Nat.le_of_lt_succ k.isLt) (hc j))

/-- The bound is uniform in the number of equations and in the sizes
of the guard coefficients. -/
theorem bounded (A : Matrix I J ℤ) (g : G → J → ℤ)
    (hH : 1 ≤ H) (hA : ∀ i j, (A i j).natAbs ≤ H) (x : J → ℚ)
    (hx : ∀ i, ∑ j, (A i j : ℚ) * x j = 0)
    (hg : ∀ a, ∑ j, (g a j : ℚ) * x j ≠ 0) :
    ∃ y : J → ℤ, (∀ i, ∑ j, A i j * y j = 0) ∧ (∀ a, ∑ j, g a j * y j ≠ 0) ∧
      ∀ j, (y j).natAbs ≤ Fintype.card G ^ 2 *
        ((Fintype.card J).factorial * H ^ Fintype.card J) := by
  obtain ⟨y,hy,hs,hb⟩ := combine A g _ (fun a => separate A (g a) hH hA x hx (hg a)) univ
  exact ⟨y,hy,fun a => hs a (mem_univ _),fun j => by simpa [pow_two] using hb j⟩

assert_kernel_only combine
assert_kernel_only bounded
#print axioms Zakharov.SmallLinear.bounded
end Zakharov.SmallLinear
