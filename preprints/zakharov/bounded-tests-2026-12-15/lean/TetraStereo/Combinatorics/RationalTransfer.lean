import TetraStereo.Combinatorics.PivotHeight
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Reduction of an allowed rational point at every sufficiently large prime

The equations can be arbitrary in number. The individual guards, rather
than the coefficients of their product, have controlled degrees and heights.
-/

namespace Zakharov.RationalTransfer
open Polynomial Finset IsFractionRing PivotHeight ScaledThreshold

private theorem num_bound {x : ℚ} {M : ℕ} (hx : x ≠ 0) (f : ℤ[X]) (hf : f ≠ 0)
    (he : aeval x f = 0) (hb : Small f M) : (num ℤ x).natAbs ≤ M := by
  by_cases h0 : f.coeff 0 = 0
  · have h := f.divX_mul_X_add
    rw [h0, C_0,add_zero] at h
    have hn : f.divX ≠ 0 := by intro hz; rw [hz, zero_mul] at h; exact hf h.symm
    have hne : aeval x f.divX = 0 := by
      rw [← h,map_mul,aeval_X] at he
      exact (mul_eq_zero.mp he).resolve_right hx
    exact num_bound hx _ hn hne (fun i => by rw [coeff_divX]; exact hb _)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr h0)
    (Int.natAbs_dvd_natAbs.mpr (num_dvd_of_is_root he))).trans (hb 0)
termination_by f.natDegree
decreasing_by
  rw [h0, C_0,add_zero] at h
  conv_rhs => rw [← h, natDegree_mul hn X_ne_zero, natDegree_X]
  exact Nat.lt_succ_self _

theorem rational_height {x : ℚ} {H : ℕ} {f : ℤ[X]} (hf : f ≠ 0)
    (he : aeval x f = 0) (hb : Small f (2^H)) :
    ∃ a b : ℤ, b ≠ 0 ∧ a.natAbs ≤ 2^H ∧ b.natAbs ≤ 2^H ∧
      algebraMap ℤ ℚ b * x = algebraMap ℤ ℚ a := by
  by_cases hx : x = 0
  · exact ⟨0,1,one_ne_zero,by simp,by simpa using Nat.one_le_pow H 2 (by decide),by simp [hx]⟩
  refine ⟨num ℤ x, den ℤ x, nonZeroDivisors.coe_ne_zero _,num_bound hx f hf he hb,?_,?_⟩
  · exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf))
      (Int.natAbs_dvd_natAbs.mpr (den_dvd_of_is_root he))).trans (hb f.natDegree)
  · rw [mul_comm]
    exact (num_mul_den_eq_num_iff_eq (A := ℤ)).mpr rfl

theorem cleared {a b : ℤ} {H D B : ℕ} {f : ℤ[X]}
    (ha : a.natAbs ≤ 2^H) (hb : b.natAbs ≤ 2^H)
    (hd : f.natDegree ≤ D) (hf : Small f (2^B)) :
    ((f.scaleRoots b).eval a).natAbs ≤ (D+1)*2^(B+D*H) := by
  rw [eval_eq_sum_range, natDegree_scaleRoots]
  apply le_trans (sum_bound _ _ (2^(B+D*H)) _)
  · rw [card_range]
    exact Nat.mul_le_mul_right _ (by omega)
  intro i hi
  have hle : i ≤ f.natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [coeff_scaleRoots, Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (hf i) (Nat.pow_le_pow_left hb _))
    (Nat.pow_le_pow_left ha _))
  rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel hle,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hd) _)

private theorem scaled {K : Type*} [Field K] (f : ℤ[X]) {t : K} {a b : ℤ}
    (he : algebraMap ℤ K b * t = algebraMap ℤ K a) :
    algebraMap ℤ K ((f.scaleRoots b).eval a) =
      (algebraMap ℤ K b)^f.natDegree * aeval t f := by
  rw [← eval₂_at_apply, ← he, scaleRoots_eval₂_mul,aeval_def]

variable {p : ℕ} [Fact p.Prime]

private theorem reduce_nonzero {c : ℤ} (hc : c ≠ 0) (hb : c.natAbs < p) :
    algebraMap ℤ (ZMod p) c ≠ 0 := by
  intro he
  apply hc
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp he) (by simpa using hb)

theorem row_caps {d H r : ℕ} (h : Direct d H r) :
    (r*d+1) ≤ 2^6 ∧ 6+(r*H+3+(r*d)*H) < 2^23 ∧
    22 ≤ H ∧ H < 2^23 ∧ 105126*(r*d) < 2^22 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem point {ι κ : Type*} [Fintype κ] {d H r : ℕ}
    (h : Direct d H r) (F : ι → ℤ[X]) (G : κ → ℤ[X]) (x : ℚ)
    (hb : ∀ i, Small (F i) (2^H)) (hc : Fintype.card κ ≤ 105126)
    (hd : ∀ i, (G i).natDegree ≤ r*d)
    (he : ∀ i, aeval x (F i) = 0) (hg : ∀ i, aeval x (G i) ≠ 0) :
    ∃ (t : ℚ) (a b : ℤ), b ≠ 0 ∧ a.natAbs ≤ 2^H ∧ b.natAbs ≤ 2^H ∧
      algebraMap ℤ ℚ b * t = algebraMap ℤ ℚ a ∧
      (∀ i, aeval t (F i) = 0) ∧ (∀ i, aeval t (G i) ≠ 0) := by
  by_cases hf : ∀ i, F i = 0
  · let g := ∏ i, G i
    have hn : g ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by
      intro h0; exact hg i (by rw [h0,map_zero]))
    obtain ⟨_,_,h22,_,hgr⟩ := row_caps h
    have hl : g.natDegree < 2^22 := by
      refine lt_of_le_of_lt ((natDegree_prod_le _ _).trans
        (sum_le_sum (fun i _ => hd i))) ?_
      rw [sum_const,smul_eq_mul,card_univ]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) hgr
    have ha : ∃ i : Fin (2^22), g.eval (i.val : ℤ) ≠ 0 := by
      by_contra! h0
      exact hn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero g
        (f := fun i : Fin (2^22) => (i.val : ℤ))
        (fun _ _ h => Fin.ext (Int.ofNat_injective h)) h0 (by rwa [Fintype.card_fin]))
    obtain ⟨i,hi⟩ := ha
    refine ⟨algebraMap ℤ ℚ (i.val : ℤ),i.val,1,one_ne_zero,?_,?_,by simp,
      fun j => by simp [hf],?_⟩
    · rw [Int.natAbs_natCast]
      exact i.isLt.le.trans (Nat.pow_le_pow_right (by decide) h22)
    · simpa using Nat.one_le_pow H 2 (by decide)
    have hu : aeval (algebraMap ℤ ℚ (i.val : ℤ)) g ≠ 0 := by
      rw [aeval_def,eval₂_at_apply]
      exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr hi
    rw [show g = ∏ i, G i from rfl,map_prod,prod_ne_zero_iff] at hu
    exact fun j => hu j (mem_univ _)
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  obtain ⟨a,b,hn,ha,hb',hr⟩ := rational_height hi (he i) (hb i)
  exact ⟨x,a,b,hn,ha,hb',hr,he,hg⟩

theorem bounded {ι κ : Type*} [Fintype κ] {d H r : ℕ}
    (h : Direct d H r) (hp : 2^(2^23) < p)
    (F : ι → ℤ[X]) (G : κ → ℤ[X]) (x : ℚ)
    (hb : ∀ i, Small (F i) (2^H)) (hc : Fintype.card κ ≤ 105126)
    (hd : ∀ i, (G i).natDegree ≤ r*d)
    (hs : ∀ i, Small (G i) (2^(r*H+3)))
    (he : ∀ i, aeval x (F i) = 0) (hg : ∀ i, aeval x (G i) ≠ 0) :
    ∃ u : ZMod p, (∀ i, aeval u (F i) = 0) ∧ (∀ i, aeval u (G i) ≠ 0) := by
  obtain ⟨t,a,b,hn,ha,hb',hr,hf,hu⟩ := point h F G x hb hc hd he hg
  obtain ⟨h6,hsize,_,hh,_⟩ := row_caps h
  have hnq := (map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr hn
  have hnp : algebraMap ℤ (ZMod p) b ≠ 0 := reduce_nonzero hn
    (lt_of_le_of_lt hb' ((Nat.pow_lt_pow_right (by decide) hh).trans hp))
  let u := algebraMap ℤ (ZMod p) a / algebraMap ℤ (ZMod p) b
  have hrp : algebraMap ℤ (ZMod p) b * u = algebraMap ℤ (ZMod p) a :=
    mul_div_cancel₀ _ hnp
  refine ⟨u,fun i => ?_,fun i => ?_⟩
  · have h0 := scaled (F i) hr
    rw [hf,mul_zero] at h0
    have hz := (map_eq_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mp h0
    have hh' := scaled (F i) hrp
    rw [hz,map_zero] at hh'
    exact (mul_eq_zero.mp hh'.symm).resolve_left (pow_ne_zero _ hnp)
  · have hz : (((G i).scaleRoots b).eval a) ≠ 0 := by
      intro h0
      have h1 := scaled (G i) hr
      rw [h0,map_zero] at h1
      exact mul_ne_zero (pow_ne_zero _ hnq) (hu i) h1.symm
    have hlt := (cleared ha hb' (hd i) (hs i)).trans (Nat.mul_le_mul_right _ h6)
    rw [← pow_add] at hlt
    have hx : algebraMap ℤ (ZMod p) (((G i).scaleRoots b).eval a) ≠ 0 :=
      reduce_nonzero hz (lt_of_le_of_lt hlt ((Nat.pow_lt_pow_right (by decide) hsize).trans hp))
    rw [scaled (G i) hrp] at hx
    exact right_ne_zero_of_mul hx

/-- The same clearing factor works for every free coordinate. The fixed
coordinates of an outer split need not be rescaled. -/
theorem integer_coordinates {σ : Type*} {d H r : ℕ} (h : Direct d H r)
    {a b : ℤ} {t : ℚ} (hn : b ≠ 0) (ha : a.natAbs ≤ 2^H) (hb : b.natAbs ≤ 2^H)
    (hr : algebraMap ℤ ℚ b * t = algebraMap ℤ ℚ a)
    (Δ : ℤ[X]) (A : σ → ℤ[X]) (hΔ : aeval t Δ ≠ 0)
    (hd : ∀ j, (A j).natDegree ≤ d-1) (hs : ∀ j, Small (A j) (2^H)) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ j, ∃ z : ℤ, z.natAbs < 2^(2^22) ∧
      algebraMap ℤ ℚ z = c * (aeval t (A j) / aeval t Δ) := by
  have hnum : 5 + (H + (d-1)*H) < 2^22 ∧ d-1+1 ≤ 2^5 := by
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
  have hnq := (map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr hn
  refine ⟨(algebraMap ℤ ℚ b)^(d-1) * aeval t Δ,
    mul_ne_zero (pow_ne_zero _ hnq) hΔ, fun j => ?_⟩
  let n := (A j).natDegree
  refine ⟨b^(d-1-n) * ((A j).scaleRoots b).eval a, ?_,?_⟩
  · have hm := cleared ha hb (le_refl n : (A j).natDegree ≤ n) (hs j)
    have hj : n ≤ d-1 := hd j
    have h5 : n+1 ≤ 2^5 := le_trans (Nat.add_le_add_right hj 1) hnum.2
    rw [Int.natAbs_mul,Int.natAbs_pow]
    apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left hb _)
      (hm.trans (Nat.mul_le_mul_right _ h5)))
    rw [← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    rw [show H*(d-1-n) + (5+(H+n*H)) = 5+(H+((d-1-n)+n)*H) by ring,
      Nat.sub_add_cancel hj]
    exact hnum.1
  · rw [map_mul,map_pow,scaled (A j) hr,← mul_assoc,← pow_add,
        Nat.sub_add_cancel (show n ≤ d-1 from hd j),mul_assoc,
        mul_div_cancel₀ _ hΔ]

assert_kernel_only rational_height
assert_kernel_only cleared
assert_kernel_only point
assert_kernel_only bounded
assert_kernel_only integer_coordinates
#print axioms Zakharov.RationalTransfer.bounded
#print axioms Zakharov.RationalTransfer.integer_coordinates
end Zakharov.RationalTransfer
