import TetraStereo.ZakharovLower
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic

/-!
# Bounded separating affine rows descend from large primes

An integer row recurring as an affine row modulo unbounded primes is
already affine over the rationals. We test it against integer dependencies
of the original columns, then clear denominators on arbitrary rational
dependencies. This avoids any bound on the source coordinates.
-/

namespace Zakharov
open Finset EmptySimplexPacking
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d : ℕ}

private theorem clear_weights (g : ι → ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∃ a : ι → ℤ, ∀ i, (a i : ℚ) = D * g i := by
  let D := ∏ i, (g i).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (g i).den_ne_zero
  have he (i : ι) : ∃ a : ℤ, (a : ℚ) = D * g i := by
    obtain ⟨t,ht⟩ := Finset.dvd_prod_of_mem (fun j => (g j).den) (mem_univ i)
    refine ⟨(t : ℤ) * (g i).num, ?_⟩
    change D = _ at ht
    rw [ht, Nat.cast_mul, mul_comm ((g i).den : ℚ), mul_assoc, Rat.den_mul_eq_num,
      Int.cast_mul, Int.cast_natCast]
  choose a ha using he
  exact ⟨D,hD,a,ha⟩

private def rowPair (v : ι → ℤ) : (ι → ℚ) →ₗ[ℚ] ℚ where
  toFun a := ∑ i, a i * (v i : ℚ)
  map_add' a b := by simp [add_mul, sum_add_distrib]
  map_smul' a b := by simp [mul_assoc, mul_sum]

/-- Modular span membership at unbounded moduli implies rational span
membership. No bound on the original integer rows is needed. -/
theorem rational_span_of_unbounded (V : κ → ι → ℤ) (r : ι → ℤ)
    (hm : ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ ∃ u : κ → ZMod p,
      ∀ i, (r i : ZMod p) = ∑ j, u j * (V j i : ZMod p)) :
    ∃ u : κ → ℚ, ∀ i, (r i : ℚ) = ∑ j, u j * (V j i : ℚ) := by
  have hz (a : ι → ℤ) (ha : ∀ j, ∑ i, a i * V j i = 0) :
      ∑ i, a i * r i = 0 := by
    by_contra ne
    obtain ⟨p,hp,u,hu⟩ := hm ((∑ i, a i * r i).natAbs + 1)
    have hmod : ((∑ i, a i * r i : ℤ) : ZMod p) = 0 := by
      simp only [Int.cast_sum, Int.cast_mul, hu, Finset.mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      simp only [mul_left_comm _ (u j), ← mul_sum, ← Int.cast_mul, ← Int.cast_sum,
        ha j, Int.cast_zero, mul_zero]
    have hle := Int.natAbs_le_of_dvd_ne_zero
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod) ne
    rw [Int.natAbs_natCast] at hle
    omega
  have ker : (⨅ j, LinearMap.ker (rowPair (V j))) ≤ LinearMap.ker (rowPair r) := by
    intro g hg
    obtain ⟨D,hD,a,ha⟩ := clear_weights g
    have hscale (v : ι → ℤ) :
        ((∑ i, a i * v i : ℤ) : ℚ) = (D : ℚ) * rowPair v g := by
      change _ = _ * ∑ i, g i * (v i : ℚ)
      simp only [Int.cast_sum, Int.cast_mul, ha, mul_assoc, Finset.mul_sum]
    have hzero (j) : ∑ i, a i * V j i = 0 := by
      have hj := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hg j)
      have hc := hscale (V j)
      rw [hj, mul_zero] at hc
      exact_mod_cast hc
    have hc := hscale r
    rw [hz a hzero, Int.cast_zero] at hc
    exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp hc.symm).resolve_left
      (show (D : ℚ) ≠ 0 by exact_mod_cast hD))
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    (mem_span_of_iInf_ker_le_ker ker)
  refine ⟨u,fun i => ?_⟩
  let e : ι → ℚ := fun k => if k = i then 1 else 0
  have val (v : ι → ℤ) : rowPair v e = (v i : ℚ) := by
    change ∑ k, e k * (v k : ℚ) = _
    simp [e,ite_mul]
  simpa [val] using (LinearMap.congr_fun hu e).symm

/-- An arbitrary finite label type can be reindexed for eventual reduction. -/
theorem finite_eventual_reduction {X : Configuration ι d} (hX : UnitConfig X) :
    ∃ M, ∀ p ≥ M, p.Prime → Hollow p (reduce p X) := by
  let e := (Fintype.equivFin ι).symm
  have hY : UnitConfig (X ∘ e) := by
    intro w hw
    let w' : Comparison ι := {
      len := w.len, left := e ∘ w.left
      mixed := by
        obtain ⟨i,j,hij⟩ := w.mixed
        exact ⟨i,j, fun h => hij (e.injective h)⟩
      terms := w.terms, right := e ∘ w.right
      support := by
        intro j
        obtain ⟨i,hi⟩ := w.support j
        exact ⟨i,congrArg e hi⟩
      coeff := w.coeff, mass := w.mass }
    exact hX w' hw
  obtain ⟨M,hM⟩ := eventual_reduction hY
  refine ⟨M, fun p hp pp f hf i j => ?_⟩
  have hf' : ∑ k, reduce p (X ∘ e) ((e.symm ∘ f) k) = 0 := by
    change ∑ k, reduce p X (e (e.symm (f k))) = 0
    simpa only [Equiv.apply_symm_apply] using hf
  simpa using congrArg e (hM p hp pp (e.symm ∘ f) hf' i j)

/-- A uniform finite bound on prime-field separating rows transfers to the
rational affine space with the same bound and the same real weights. -/
theorem short_rational (X : Configuration ι d) (hX : UnitConfig X) (θ : ι → ℝ) (B : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], Hollow p (reduce p X) →
      ∃ r : ι → ℤ, (∀ i, |r i| ≤ (B : ℤ)) ∧
        (∃ c : ZMod p, ∃ u : Fin d → ZMod p, ∀ i,
          (r i : ZMod p) = c + ∑ j, u j * reduce p X i j) ∧
        ¬ ∃ k : ℤ, ∑ i, θ i * (r i : ℝ) = (k : ℝ)) :
    ∃ r : ι → ℤ, (∀ i, |r i| ≤ (B : ℤ)) ∧
      (∃ c : ℚ, ∃ u : Fin d → ℚ, ∀ i,
        (r i : ℚ) = c + ∑ j, u j * (X i j : ℚ)) ∧
      ¬ ∃ k : ℤ, ∑ i, θ i * (r i : ℝ) = (k : ℝ) := by
  let Box := ↥(Finset.Icc (-(B : ℤ)) B)
  let V : Option (Fin d) → ι → ℤ
    | none => fun _ => 1
    | some j => fun i => X i j
  let good (p : ℕ) (r : ι → Box) :=
    (∃ u : Option (Fin d) → ZMod p, ∀ i,
      ((r i).val : ZMod p) = ∑ j, u j * (V j i : ZMod p)) ∧
    ¬ ∃ k : ℤ, ∑ i, θ i * ((r i).val : ℝ) = (k : ℝ)
  obtain ⟨M,hM⟩ := finite_eventual_reduction hX
  have hall (N : ℕ) : ∃ p, N ≤ p ∧ ∃ r, good p r := by
    obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (max N M)
    letI : Fact p.Prime := ⟨pp⟩
    obtain ⟨r,hr,⟨c,u,hu⟩,hn⟩ := h p (hM p (le_of_max_le_right hp) pp)
    refine ⟨p,le_of_max_le_left hp,fun i => ⟨r i, mem_Icc.mpr (abs_le.mp (hr i))⟩,
      ⟨fun j => j.elim c u,fun i => ?_⟩,hn⟩
    simpa [V, Fintype.sum_option, reduce] using hu i
  obtain ⟨r,hr⟩ := recurring (R := good) hall
  obtain ⟨_,_,_,hn⟩ := hr 0
  have hm (N : ℕ) : ∃ p : ℕ, N ≤ p ∧ ∃ u : Option (Fin d) → ZMod p,
      ∀ i, ((r i).val : ZMod p) = ∑ j, u j * (V j i : ZMod p) := by
    obtain ⟨p,hp,hu,_⟩ := hr N
    exact ⟨p,hp,hu⟩
  obtain ⟨v,hv⟩ := rational_span_of_unbounded V (fun i => (r i).val) hm
  refine ⟨fun i => (r i).val, fun i => abs_le.mpr (mem_Icc.mp (r i).property),
    ⟨v none, fun j => v (some j),fun i => ?_⟩,hn⟩
  simpa [V, Fintype.sum_option] using hv i

assert_kernel_only Zakharov.rational_span_of_unbounded
assert_kernel_only Zakharov.finite_eventual_reduction
assert_kernel_only Zakharov.short_rational
end Zakharov
