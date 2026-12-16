import TetraStereo.Combinatorics.PivotTransfer
import TetraStereo.Combinatorics.ScaledThreshold

/-!
# Integer height control for the univariate elimination

A short interpolation proof with divided differences. Removing one node
increases the bound on values by at most two. There is no analytic estimate
and no assumption that the pivot remains separable after reduction.
-/
namespace Zakharov.PivotHeight
open Polynomial Finset

def Small (f : ℤ[X]) (M : ℕ) := ∀ i, (f.coeff i).natAbs ≤ M

theorem sum_bound {ι : Type*} (s : Finset ι) (f : ι → ℤ) (B : ℕ)
    (hf : ∀ i ∈ s, (f i).natAbs ≤ B) : (∑ i ∈ s, f i).natAbs ≤ s.card * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul]
    have ha := hf i (mem_insert_self i s)
    have hb := ih (fun j hj => hf j (mem_insert_of_mem hj))
    omega

private theorem interpolate (d : ℕ) (f : ℤ[X]) (B : ℕ) (s : Finset ℕ)
    (hd : f.natDegree ≤ d) (hs : d < s.card)
    (hb : ∀ i ∈ s, i < 40 ∧ (f.eval (i : ℤ)).natAbs ≤ B) :
    Small f (128^d * B) := by
  induction d generalizing f B s with
  | zero =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hs
    have h := (hb i hi).2
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    rw [e,eval_C] at h
    intro j
    rw [e,coeff_C]
    split <;> simp [h]
  | succ d ih =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hs)
    have ⟨ha',hfa⟩ := hb a ha
    obtain ⟨r,hr⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := (a : ℤ))
    have hm : r.natDegree ≤ d := by
      by_cases h : r = 0
      · simp [h]
      have hl : (f-C (f.eval (a : ℤ))).natDegree ≤ d+1 :=
        natDegree_sub_le _ _ |>.trans (max_le hd (by simp))
      rw [hr,natDegree_mul (X_sub_C_ne_zero _) h,natDegree_X_sub_C] at hl
      omega
    have hi : Small r (128^d * (2*B)) := by
      refine ih r _ (s.erase a) hm (by rw [card_erase_of_mem ha]; omega) ?_
      intro i hi
      obtain ⟨hne,his⟩ := mem_erase.mp hi
      obtain ⟨hi',hfi⟩ := hb i his
      refine ⟨hi',?_⟩
      have h1 : 1 ≤ ((i : ℤ) - (a : ℤ)).natAbs := by omega
      have h2 := congrArg (eval (i : ℤ)) hr
      simp only [eval_sub,eval_C,eval_mul,eval_X] at h2
      have h3 := Nat.mul_le_mul_right (r.eval (i : ℤ)).natAbs h1
      rw [one_mul,← Int.natAbs_mul,← h2] at h3
      omega
    intro j
    rw [sub_mul] at hr
    have he := congrArg (fun p : ℤ[X] => p.coeff j) hr
    simp only [coeff_sub,coeff_C_mul] at he
    have ht := hi j
    have hmul : ((a : ℤ)*r.coeff j).natAbs ≤ 40*(128^d*(2*B)) := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul ha'.le ht
    have hu : ((X*r).coeff j).natAbs ≤ 128^d*(2*B) := by
      cases j with
      | zero => simp
      | succ j => rw [coeff_X_mul]; exact hi j
    have hv : ((C (f.eval (a : ℤ))).coeff j).natAbs ≤ B := by
      rw [coeff_C]; split <;> simp [hfa]
    have hg := Nat.mul_le_mul_right B (show 1 ≤ 128^d from Nat.one_le_pow d 128 (by decide))
    rw [pow_succ, Nat.mul_right_comm]
    rw [Nat.mul_left_comm (128^d) 2] at hmul hu
    omega

theorem divisor_bound {f q : ℤ[X]} {H : ℕ} (hf : f ≠ 0) (hd : f.natDegree ≤ 19)
    (hb : Small f (2^H)) (hq : q ∣ f) : Small q (2^(H+400)) := by
  let s := Finset.range 40
  let t := s.filter (fun i : ℕ => f.eval (i : ℤ) ≠ 0)
  have hs : 19 < t.card := by
    have he := Finset.card_filter_add_card_filter_not (s := s) (fun i => f.eval (i : ℤ) ≠ 0)
    let u := s.filter (fun i : ℕ => ¬ f.eval (i : ℤ) ≠ 0)
    change t.card + u.card = _ at he
    have hl : u.card ≤ 19 := by
      by_contra! h
      apply hf
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
        (f := fun i : u => (i.val : ℤ)) (fun i j hij => Subtype.ext (Int.ofNat_injective hij))
      · exact fun i => not_not.mp (mem_filter.mp i.property).2
      · rw [Fintype.card_coe]; omega
    have h40 : s.card = 40 := card_range _
    omega
  have hv : ∀ i ∈ t, i < 40 ∧ (q.eval (i : ℤ)).natAbs ≤ 20 * (2^H * 64^19) := by
    intro i hi
    obtain ⟨his,hne⟩ := mem_filter.mp hi
    have hi40 := mem_range.mp his
    refine ⟨hi40, le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hne)
      (Int.natAbs_dvd_natAbs.mpr (map_dvd (evalRingHom (i : ℤ)) hq))) ?_⟩
    rw [eval_eq_sum_range' (show f.natDegree < 20 by omega)]
    apply le_trans (sum_bound _ _ (2^H * 64^19) _)
    · rw [card_range]
    intro j hj
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hb j) ((Nat.pow_le_pow_left (by omega : i ≤ 64) j).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hj))))
  have hu := interpolate 19 q _ t ((natDegree_le_of_dvd hq hf).trans hd) hs hv
  intro j
  apply (hu j).trans
  rw [pow_add, show 128^19*(20*(2^H*64^19)) = 2^H*(128^19*20*64^19) by ring]
  exact Nat.mul_le_mul_left _ (by decide +kernel)

private theorem determinant {n H : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hn : n ≤ 64)
    (hb : ∀ i j, (A i j).natAbs ≤ 2^H) : A.det.natAbs ≤ 2^(n*(H+6)) := by
  induction n with
  | zero => simp [Matrix.det_fin_zero]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    apply le_trans (sum_bound _ _ (2^H * 2^(n*(H+6))) _)
    · rw [card_univ,Fintype.card_fin,Nat.succ_mul n (H+6),pow_add _ (n*(H+6)),pow_add 2 H 6]
      rw [show 2^(n*(H+6))*(2^H*2^6) = 64*(2^H*2^(n*(H+6))) by ring]
      exact Nat.mul_le_mul_right _ hn
    intro j _
    rw [Int.natAbs_mul, Int.natAbs_mul,Int.natAbs_pow]
    simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
    exact Nat.mul_le_mul (hb _ _) (ih _ (by omega) (fun i k => hb _ _))

theorem resultant_bound {q f : ℤ[X]} {d H : ℕ}
    (hd : d ≤ 19) (hq : q.natDegree ≤ d) (hf : f.natDegree ≤ d)
    (h1 : Small q (2^H)) (h2 : Small f (2^H)) :
    (q.resultant f).natAbs ≤ 2^(2*d*(H+6)) := by
  apply le_trans (determinant (H := H) (q.sylvester f q.natDegree f.natDegree)
    (by omega) ?_)
  · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  intro i j
  induction j using Fin.addCases <;> simp [sylvester] <;> split
  all_goals first | apply h1 | apply h2 | simp

open Zakharov.ScaledThreshold

/-- Every reduced solution of the bounded univariate system lifts to *some*
solution in characteristic zero. The guard may have arbitrary degree and height. -/
theorem bounded {ι : Type*} {p d H r : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (h : Direct d H r) (hp : 2^(2^23) < p)
    (F : ι → ℤ[X]) (G : ℤ[X]) (u : ZMod p)
    (hd : ∀ i, (F i).natDegree ≤ d) (hb : ∀ i, Small (F i) (2^H))
    (he : ∀ i, ((F i).map (Int.castRingHom (ZMod p))).eval u = 0)
    (hg : (G.map (Int.castRingHom (ZMod p))).eval u ≠ 0) :
    ∃ t : K, (∀ i, aeval t ((F i).map (Int.castRingHom ℚ)) = 0) ∧
      aeval t (G.map (Int.castRingHom ℚ)) ≠ 0 := by
  have h19 : d ≤ 19 := by unfold Direct at h; omega
  have hsize : H < 2^23 := by unfold Direct at h; omega
  by_cases h0 : ∀ i, F i = 0
  · have hn : G ≠ 0 := by rintro rfl; simp at hg
    have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    have hQ := (Polynomial.map_ne_zero_iff hinj).mpr hn
    have hK := (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hQ
    haveI : Infinite K := Infinite.of_injective _ (algebraMap ℚ K).injective
    by_contra! hc
    apply hK
    apply eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro x _
    change eval x _ = eval x (0 : K[X])
    rw [eval_map,← aeval_def,eval_zero]
    exact hc x (by simp [h0])
  push Not at h0
  obtain ⟨j,hj⟩ := h0
  have hn : (F j).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro hz
    apply hj
    ext i
    have heq : ((F j).coeff i : ZMod p) = 0 := by
      simpa using congrArg (fun g : (ZMod p)[X] => g.coeff i) hz
    rw [coeff_zero]
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp heq)
      (by
        rw [Int.natAbs_natCast]
        exact lt_of_le_of_lt (hb j i)
          ((Nat.pow_lt_pow_right (by decide) hsize).trans hp))
  refine PivotTransfer.transfer K F G u j hn he hg ?_
  intro q hq _ _ i
  have hqd := (natDegree_le_of_dvd hq hj).trans (hd j)
  have hqb := divisor_bound hj ((hd j).trans h19) (hb j) hq
  have hfb : Small (F i) (2^(H+400)) :=
    fun t => (hb i t).trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact direct_survival h hp (Or.inl (resultant_bound h19 hqd (hd i) hqb hfb))

assert_kernel_only divisor_bound
assert_kernel_only resultant_bound
assert_kernel_only bounded
#print axioms Zakharov.PivotHeight.bounded
end Zakharov.PivotHeight
