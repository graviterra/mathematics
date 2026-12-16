import TetraStereo.ZakharovLower
import TetraStereo.Combinatorics.ShortMinors
import Mathlib.Data.Real.Basic

/-!
# How a failed target test yields weights on the saturated row space

The normalized multiplicities are positive exactly on the left list's
support. Surjectivity makes all of them positive. An affine row has integral average
by reduction in the finite case, and by the signed expression in the
rational case.
-/

namespace Zakharov.ShortTarget
open Finset
open scoped Classical

variable {I ι : Type} [Fintype I] [Fintype ι] {n d p : ℕ}

/-- Normalized multiplicities, in the form needed for both source fields. -/
theorem multiplicities (f : Fin n → ι) (hn : 0 < n)
    : ∃ θ : ι → ℝ, (∀ i, 0 ≤ θ i) ∧ (∀ i, 0 < θ i ↔ ∃ j, f j = i) ∧ (∑ i, θ i) = 1 ∧
      ∀ r : ι → ℤ, (∃ k : ℤ, (∑ i, r (f i)) = (n : ℤ) * k) →
        ∃ k : ℤ, ∑ i, θ i * (r i : ℝ) = (k : ℝ) := by
  let θ : ι → ℝ := fun i => ∑ j, if f j = i then (1:ℝ) / n else 0
  have hl : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp := one_div_pos.mpr hl
  have hnn (i : ι) (j : Fin n) : 0 ≤ if f j = i then (1:ℝ) / n else 0 := by
    split
    · exact hp.le
    · exact le_rfl
  refine ⟨θ, fun i => sum_nonneg (fun j _ => hnn i j), ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro hi
      by_contra h
      have hzero : θ i = 0 := sum_eq_zero fun j _ => if_neg (fun he => h ⟨j,he⟩)
      exact hi.ne' hzero
    · rintro ⟨j,hj⟩
      exact sum_pos' (fun k _ => hnn i k) ⟨j, mem_univ j, by rw [if_pos hj]; exact hp⟩
  · unfold θ
    rw [sum_comm]
    simp [hl.ne']
  · rintro r ⟨k,hk⟩
    refine ⟨k, ?_⟩
    have expand : ∑ i, θ i * (r i : ℝ) =
        (1:ℝ)/n * ∑ j, (r (f j) : ℝ) := by
      simp only [θ, sum_mul, ite_mul, zero_mul]
      rw [sum_comm, mul_sum]
      simp
    rw [expand, mul_comm ((1:ℝ)/n), ← mul_div_assoc, mul_one, div_eq_iff hl.ne',
      mul_comm (k:ℝ)]
    exact_mod_cast hk

omit [Fintype ι] in
theorem affine_span {K : Type} [Field K] (A : Matrix I ι K)
    (X : ι → Fin d → K)
    (hf : ∀ i, ∃ c : K, ∃ u : Fin d → K, ∀ j, A i j = c + ∑ k, u k * X j k)
    (r : ι → K) (hr : r ∈ Submodule.span K (Set.range A.row)) :
    ∃ c : K, ∃ u : Fin d → K, ∀ j, r j = c + ∑ k, u k * X j k := by
  choose c u hu using hf
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hr
  refine ⟨∑ i, v i * c i, fun k => ∑ i, v i * u i k, fun j => ?_⟩
  have h := congrFun hv.symm j
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row] at h
  rw [h]
  simp only [hu, mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- Prime-field zero sums give integral averages on the entire saturated
span, even if some labels have zero multiplicity. -/
theorem prime_support [DecidableEq I] [Fact p.Prime] (A : Matrix I ι ℤ) (B : I → ℕ)
    (hb : ∀ i j, (A i j).natAbs ≤ B i)
    (hA : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row)
    (hp : (Fintype.card I).factorial * (∏ i, B i) < p)
    (X : ι → Fin d → ZMod p)
    (hf : ∀ i, ∃ c : ZMod p, ∃ u : Fin d → ZMod p, ∀ j,
      (A i j : ZMod p) = c + ∑ k, u k * X j k)
    (f : Fin p → ι) (hz : ∑ i, X (f i) = 0) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j, 0 < w j ↔ ∃ i, f i = j) ∧ (∑ j, w j = 1) ∧
      ∀ r : ι → ℤ, (fun j => (r j : ℚ)) ∈ Submodule.span ℚ
        (Set.range (A.map (Int.castRingHom ℚ)).row) →
        ∃ k : ℤ, ∑ i, w i * (r i : ℝ) = (k : ℝ) := by
  obtain ⟨w,hnn,hpos,hs,hw⟩ := multiplicities f (Fact.out : p.Prime).pos
  refine ⟨w,hnn,hpos,hs,fun r hr => hw r ?_⟩
  have hmod := ShortMinors.saturated_mod A B hb hA hp r hr
  obtain ⟨c,u,hu⟩ := affine_span (A.map (Int.castRingHom (ZMod p))) X hf _ hmod
  have hx (k : Fin d) : ∑ i, X (f i) k = 0 := by
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hz k
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sum]
  simp only [hu, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, zero_add]
  rw [sum_comm]
  simp only [← mul_sum, hx, mul_zero, sum_const_zero]

/-- Surjectivity gives strict positivity on every label. -/
theorem prime [DecidableEq I] [Fact p.Prime] (A : Matrix I ι ℤ) (B : I → ℕ)
    (hb : ∀ i j, (A i j).natAbs ≤ B i)
    (hA : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row)
    (hp : (Fintype.card I).factorial * (∏ i, B i) < p)
    (X : ι → Fin d → ZMod p)
    (hf : ∀ i, ∃ c : ZMod p, ∃ u : Fin d → ZMod p, ∀ j,
      (A i j : ZMod p) = c + ∑ k, u k * X j k)
    (f : Fin p → ι) (hsurj : Function.Surjective f) (hz : ∑ i, X (f i) = 0) :
    ∃ w : ι → ℝ, (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧
      ∀ r : ι → ℤ, (fun j => (r j : ℚ)) ∈ Submodule.span ℚ
        (Set.range (A.map (Int.castRingHom ℚ)).row) →
        ∃ k : ℤ, ∑ i, w i * (r i : ℝ) = (k : ℝ) := by
  obtain ⟨w,_,hpos,hs,hw⟩ := prime_support A B hb hA hp X hf f hz
  exact ⟨w,fun j => (hpos j).mpr (hsurj j),hs,hw⟩

omit [Fintype ι] in
private theorem agrees_of_affine (X : Configuration ι d) (w : Comparison ι)
    (hz : ∀ j, w.agrees (fun i => X i j)) (r : ι → ℤ)
    (c : ℚ) (u : Fin d → ℚ)
    (hu : ∀ j, (r j : ℚ) = c + ∑ k, u k * (X j k : ℚ)) :
    w.agrees r := by
  have he (k : Fin d) : (∑ i, (X (w.left i) k : ℚ)) =
      (w.len : ℚ) * ∑ j, (w.coeff j : ℚ) * (X (w.right j) k : ℚ) := by
    have h := hz k
    unfold Comparison.agrees at h
    exact_mod_cast h
  have hm : ∑ j, (w.coeff j : ℚ) = 1 := by exact_mod_cast w.mass
  have hleft : (∑ i, (r (w.left i) : ℚ)) = (w.len : ℚ) * c +
      ∑ k, u k * ∑ i, (X (w.left i) k : ℚ) := by
    simp only [hu, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_comm]
    simp only [mul_sum]
  have hright : (∑ j, (w.coeff j : ℚ) * (r (w.right j) : ℚ)) = c +
      ∑ k, u k * ∑ j, (w.coeff j : ℚ) * (X (w.right j) k : ℚ) := by
    simp only [hu, mul_add, sum_add_distrib, ← sum_mul, hm, one_mul, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  have h : (∑ i, (r (w.left i) : ℚ)) = (w.len : ℚ) *
      ∑ j, (w.coeff j : ℚ) * (r (w.right j) : ℚ) := by
    rw [hleft, hright, mul_add]
    simp only [he, mul_sum, mul_left_comm]
  unfold Comparison.agrees
  exact_mod_cast h

/-- Rational affine realizations use the original signed witnesses.
There is no size or independence hypothesis in this direction. -/
theorem rational_support (A : Matrix I ι ℤ) (X : Configuration ι d)
    (hf : ∀ i, ∃ c : ℚ, ∃ u : Fin d → ℚ, ∀ j,
      (A i j : ℚ) = c + ∑ k, u k * (X j k : ℚ))
    (w : Comparison ι)
    (hz : ∀ j, w.agrees (fun i => X i j)) :
    ∃ θ : ι → ℝ, (∀ j, 0 ≤ θ j) ∧ (∀ j, 0 < θ j ↔ ∃ i, w.left i = j) ∧ (∑ j, θ j = 1) ∧
      ∀ r : ι → ℤ, (fun j => (r j : ℚ)) ∈ Submodule.span ℚ
        (Set.range (A.map (Int.castRingHom ℚ)).row) →
        ∃ k : ℤ, ∑ i, θ i * (r i : ℝ) = (k : ℝ) := by
  obtain ⟨i,_,_⟩ := w.mixed
  have hn : 0 < w.len := (Nat.zero_le _).trans_lt i.isLt
  obtain ⟨θ,hnn,hpos,hs,hθ⟩ := multiplicities w.left hn
  refine ⟨θ,hnn,hpos,hs,fun r hr => hθ r ?_⟩
  obtain ⟨c,u,hu⟩ := affine_span (A.map (Int.castRingHom ℚ)) (fun i k => (X i k : ℚ)) hf _ hr
  exact ⟨_,agrees_of_affine X w hz r c u hu⟩

/-- Surjectivity of the positive list gives strict positivity on every label. -/
theorem rational (A : Matrix I ι ℤ) (X : Configuration ι d)
    (hf : ∀ i, ∃ c : ℚ, ∃ u : Fin d → ℚ, ∀ j,
      (A i j : ℚ) = c + ∑ k, u k * (X j k : ℚ))
    (w : Comparison ι) (hsurj : Function.Surjective w.left)
    (hz : ∀ j, w.agrees (fun i => X i j)) :
    ∃ θ : ι → ℝ, (∀ j, 0 < θ j) ∧ (∑ j, θ j = 1) ∧
      ∀ r : ι → ℤ, (fun j => (r j : ℚ)) ∈ Submodule.span ℚ
        (Set.range (A.map (Int.castRingHom ℚ)).row) →
        ∃ k : ℤ, ∑ i, θ i * (r i : ℝ) = (k : ℝ) := by
  obtain ⟨θ,_,hpos,hs,hθ⟩ := rational_support A X hf w hz
  exact ⟨θ,fun j => (hpos j).mpr (hsurj j),hs,hθ⟩

assert_kernel_only Zakharov.ShortTarget.prime_support
assert_kernel_only Zakharov.ShortTarget.rational_support
assert_kernel_only Zakharov.ShortTarget.prime
assert_kernel_only Zakharov.ShortTarget.rational

end Zakharov.ShortTarget
