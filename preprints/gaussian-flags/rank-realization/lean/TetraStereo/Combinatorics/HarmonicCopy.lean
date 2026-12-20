import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Harmonic replication of a source block. Indices are zero-based.
The same order of the qm slots compares all occurrences of the block.
-/
namespace Graviterra.HarmonicCopy

open Finset Filter Topology
noncomputable section

def H (m : ℕ) : ℝ := ∑ i ∈ range m, 1 / ((i : ℝ) + 1)

def weight (m i : ℕ) : ℝ := √(1 / ((i : ℝ) + 1) / H m)

def padded (m i : ℕ) : ℝ := if i < m then weight m i else 0

def copy (m q i : ℕ) : ℝ := weight m (i / q) / √(q : ℝ)

def defect (m q : ℕ) : ℝ := ∑ i ∈ range (q*m), (padded m i - copy m q i)^2

variable {m q i : ℕ}

@[simp] lemma H_zero : H 0 = 0 := by simp [H]

lemma H_nonneg (n : ℕ) : 0 ≤ H n :=
  sum_nonneg fun _ _ => by positivity

lemma H_pos (hm : 0 < m) : 0 < H m :=
  sum_pos (fun _ _ => by positivity) ⟨0,mem_range.mpr hm⟩

lemma H_mono : Monotone H := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

theorem H_diverges : Tendsto H atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

lemma formula (m i : ℕ) : weight m i = 1 / √(((i : ℝ) + 1) * H m) := by
  rw [weight,div_div,one_div,Real.sqrt_inv,one_div]

lemma weight_nonneg (m i : ℕ) : 0 ≤ weight m i := Real.sqrt_nonneg _

lemma weight_sq (m i : ℕ) : weight m i ^ 2 = 1 / ((i : ℝ) + 1) / H m :=
  Real.sq_sqrt (div_nonneg (by positivity) (H_nonneg _))

lemma weight_le_first (m i : ℕ) : weight m i ≤ weight m 0 := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (H_nonneg _)
  apply one_div_le_one_div_of_le (by positivity)
  simp

theorem max_tends_zero : Tendsto (fun m => weight m 0) atTop (𝓝 0) := by
  simpa [weight] using
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop H_diverges).sqrt

theorem uniform_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ i, weight m i < ε := by
  filter_upwards [max_tends_zero.eventually (gt_mem_nhds hε)] with m h i
  exact (weight_le_first m i).trans_lt h

lemma weight_prefix (m k : ℕ) : ∑ i ∈ range k, weight m i ^ 2 = H k / H m := by
  simp only [weight_sq,H,div_eq_mul_inv,sum_mul]

theorem weight_unit (hm : 0 < m) : ∑ i ∈ range m, weight m i ^ 2 = 1 :=
  (weight_prefix m m).trans (div_self (H_pos hm).ne')

/-- Reorder entire source blocks in one permutation. Before the permutation
there are q runs of length m. Afterwards there are m runs of length q. -/
def slot (m q : ℕ) : Equiv.Perm (Fin (q*m)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin q) (Fin m)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm m q))))

theorem copy_arranged (j : Fin q) (k : Fin m) :
    copy m q (slot m q (finProdFinEquiv (j,k))) = weight m k / √(q : ℝ) := by
  have hq : 0 < q := Nat.zero_le j.val |>.trans_lt j.isLt
  simp only [slot, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply]
  change copy m q (j.val + q * k.val) = _
  rw [copy,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt j.isLt,zero_add]

lemma copy_nonneg (m q i : ℕ) : 0 ≤ copy m q i :=
  div_nonneg (weight_nonneg _ _) (Real.sqrt_nonneg _)

lemma copy_sq (m q i : ℕ) :
    copy m q i ^ 2 = weight m (i / q) ^ 2 / (q : ℝ) := by
  rw [copy,div_pow,Real.sq_sqrt (by positivity)]

lemma copy_le (hq : 0 < q) (m i : ℕ) : copy m q i ≤ weight m i := by
  rw [← sq_le_sq₀ (copy_nonneg _ _ _) (weight_nonneg _ _),copy_sq,weight_sq,weight_sq,
    div_right_comm _ (H m),div_div 1 _ (q:ℝ)]
  apply div_le_div_of_nonneg_right _ (H_nonneg _)
  apply one_div_le_one_div_of_le (by positivity)
  rw [mul_comm]
  exact_mod_cast Nat.succ_le_of_lt (Nat.lt_mul_div_succ i hq)

/-- Every complete run of q slots has exactly the original slot's mass. -/
lemma copy_block (hq : 0 < q) (m k : ℕ) :
    ∑ j ∈ range q, copy m q (q*k+j) ^ 2 = weight m k ^ 2 := by
  calc
    _ = ∑ _j ∈ range q, weight m k ^ 2 / (q : ℝ) := by
      refine sum_congr rfl fun j hj => ?_
      rw [copy_sq,Nat.add_comm,Nat.add_mul_div_left _ _ hq,
        Nat.div_eq_of_lt (mem_range.mp hj),zero_add]
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]

theorem copy_prefix (hq : 0 < q) (m k : ℕ) :
    ∑ i ∈ range (q*k), copy m q i ^ 2 = H k / H m := by
  rw [← weight_prefix]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih,copy_block hq,sum_range_succ]

theorem copy_unit (hm : 0 < m) (hq : 0 < q) :
    ∑ i ∈ range (q*m), copy m q i ^ 2 = 1 :=
  (copy_prefix hq m m).trans (div_self (H_pos hm).ne')

lemma split_chart (hq : 0 < q) (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (q*m), f i =
      ∑ i ∈ range m, f i + ∑ i ∈ range (q*m-m), f (m+i) := by
  rw [← sum_range_add,Nat.add_sub_of_le (Nat.le_mul_of_pos_left m hq)]

lemma padded_head (hi : i < m) : padded m i = weight m i := if_pos hi

@[simp] lemma padded_tail (m i : ℕ) : padded m (m+i) = 0 := by
  simp [padded]

theorem padded_unit (hm : 0 < m) (hq : 0 < q) :
    ∑ i ∈ range (q*m), padded m i ^ 2 = 1 := by
  rw [split_chart hq]
  simp only [padded_tail,zero_pow (by decide : 2 ≠ 0),sum_const_zero,add_zero]
  refine Eq.trans (sum_congr rfl ?_) (weight_unit hm)
  intro i hi
  rw [padded_head (mem_range.mp hi)]

/-- Mass in the copied slots past the end of the source support. -/
def tail (m q : ℕ) : ℝ := ∑ j ∈ range (q*m-m), copy m q (m+j) ^ 2

lemma tail_eq (hm : 0 < m) (hq : 0 < q) :
    tail m q = 1 - ∑ i ∈ range m, copy m q i ^ 2 := by
  have h := copy_unit hm hq
  rw [split_chart hq,add_comm] at h
  exact eq_sub_of_add_eq h

lemma defect_nonneg (m q : ℕ) : 0 ≤ defect m q := sum_nonneg fun _ _ => sq_nonneg _

theorem defect_le_twice_tail (hm : 0 < m) (hq : 0 < q) :
    defect m q ≤ 2 * tail m q := by
  have h : ∑ i ∈ range m, (padded m i - copy m q i)^2 ≤ tail m q := by
    rw [tail_eq hm hq,← weight_unit hm,← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    rw [padded_head (mem_range.mp hi)]
    nlinarith only [mul_le_mul_of_nonneg_right (copy_le hq m i) (copy_nonneg m q i)]
  rw [defect,split_chart hq,two_mul]
  apply add_le_add h
  simp [tail]

theorem tail_le (hm : 0 < m) (hq : 0 < q) :
    tail m q ≤ (H m - H (m/q)) / H m := by
  rw [tail_eq hm hq,sub_div,div_self (H_pos hm).ne',← copy_prefix hq]
  exact sub_le_sub_left (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.mul_div_le m q)) (fun _ _ _ => sq_nonneg _)) _

theorem harmonic_bound (hm : 0 < m) (hq : 0 < q) :
    defect m q ≤ 2 * (H m - H (m/q)) / H m := by
  rw [mul_div_assoc]
  exact (defect_le_twice_tail hm hq).trans (mul_le_mul_of_nonneg_left (tail_le hm hq) (by norm_num))

/-- Split the tail after k into consecutive runs of length k+1.
The run numbered t starts with denominator (t+1)(k+1). -/
lemma H_blocks (k t : ℕ) : H (k+t*(k+1)) ≤ H k + H t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have block : (∑ i ∈ range (k+1), 1 / (((k+t*(k+1)+i:ℕ):ℝ)+1)) ≤ 1 / ((t:ℝ)+1) := by
      calc
        _ ≤ ∑ _i ∈ range (k+1), 1 / (((t:ℝ)+1)*((k:ℝ)+1)) := by
          apply sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          nlinarith only [Nat.cast_nonneg (α := ℝ) i]
        _ = _ := by
          rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← div_div,
            mul_div_cancel₀ _ (by positivity : (k:ℝ) + 1 ≠ 0)]
    rw [Nat.succ_mul,← Nat.add_assoc]
    unfold H at ih ⊢
    rw [sum_range_add,sum_range_succ (fun i => 1 / ((i:ℝ)+1)) t,← add_assoc]
    exact add_le_add ih block

/-- The tail numerator is uniformly bounded by H(q−1), attained at m=q−1. -/
theorem H_gap (m : ℕ) (hq : 0 < q) : H m - H (m/q) ≤ H (q-1) := by
  have bound : m ≤ m/q + (q-1)*(m/q+1) := by
    have h := Nat.lt_mul_div_succ m hq
    have eq : q * (m/q+1) = (q-1) * (m/q+1) + (m/q+1) := by
      rw [← Nat.succ_mul,show (q-1).succ = q by omega]
    omega
  rw [sub_le_iff_le_add']
  exact (H_mono bound).trans (H_blocks _ _)

theorem H_gap_attained (hq : 0 < q) : H (q-1) - H ((q-1)/q) = H (q-1) := by
  rw [Nat.div_eq_of_lt (by omega : q - 1 < q),H_zero,sub_zero]

theorem uniform_bound (hm : 0 < m) (hq : 0 < q) :
    defect m q ≤ 2 * H (q-1) / H m :=
  (harmonic_bound hm hq).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (H_gap m hq) (by norm_num)) (H_nonneg _))

theorem defect_tends_zero (hq : 0 < q) :
    Tendsto (fun m => defect m q) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 2 * H (q-1))).div_atTop H_diverges)
    (Eventually.of_forall fun m => defect_nonneg m q) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact uniform_bound hm hq

theorem distance_tends_zero (hq : 0 < q) :
    Tendsto (fun m => √(defect m q)) atTop (𝓝 0) := by
  simpa using (defect_tends_zero hq).sqrt

/-- Uniform in both parameters. The deficit from twice the first
min(q,m) slots of the source mass is at most 4/H m. -/
theorem upper (hm : 0 < m) (hq : 0 < q) :
    defect m q ≤ 2 * H (min q m) / H m := by
  rcases le_total q m with h | h
  · rw [min_eq_left h]
    exact (uniform_bound hm hq).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (H_mono (Nat.sub_le _ _)) (by norm_num)) (H_nonneg _))
  rw [min_eq_right h]
  exact (harmonic_bound hm hq).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_self _ (H_nonneg _)) (by norm_num)) (H_nonneg _))

lemma first_loss (hm : 0 < m) (hq : 0 < q) (r : ℕ) (hr : r ≤ m) :
    2 * ((∑ i ∈ range r, weight m i ^ 2) -
      ∑ i ∈ range r, weight m i * copy m q i) ≤ defect m q := by
  have h := sum_le_sum_of_subset_of_nonneg
    (f := fun i => weight m i ^ 2 - weight m i * copy m q i)
    (range_mono hr) (fun i _ _ => by
      simp only [sq]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (copy_le hq _ _) (weight_nonneg _ _)))
  simp only [sum_sub_distrib,weight_unit hm] at h
  rw [defect,split_chart hq]
  simp only [padded_tail,zero_sub,neg_sq]
  have head : ∑ i ∈ range m, (padded m i - copy m q i) ^ 2 =
      1 - 2 * ∑ i ∈ range m, weight m i * copy m q i + ∑ i ∈ range m, copy m q i ^ 2 := by
    rw [← weight_unit hm,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [padded_head (mem_range.mp hi)]
    ring
  have tailmass := tail_eq hm hq
  unfold tail at tailmass
  rw [head,tailmass]
  rw [weight_prefix] at h ⊢
  linarith only [h]

/-- Discrete telescoping avoids a logarithmic loss from Cauchy–Schwarz
on the leading run, even when that run is very long. -/
lemma inv_sqrt_sum (r : ℕ) :
    ∑ i ∈ range r, 1 / √((i:ℝ)+1) ≤ 2 * √(r:ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have step : 1 / √((r:ℝ)+1) ≤ 2 * (√((r:ℝ)+1) - √(r:ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ (r:ℝ)+1),
        Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r),sq_nonneg (√((r:ℝ)+1) - √(r:ℝ))]
    linarith only [ih,step]

lemma initial_overlap (m : ℕ) (hq : 0 < q) (r : ℕ) (hr : r ≤ q) :
    ∑ i ∈ range r, weight m i * copy m q i ≤ 2 / H m := by
  calc
    _ = ∑ i ∈ range r, 1 / √((i:ℝ)+1) / √(q:ℝ) / H m := by
      apply sum_congr rfl
      intro i hi
      have hiq := (mem_range.mp hi).trans_le hr
      rw [copy,Nat.div_eq_of_lt hiq,formula,formula,Nat.cast_zero,zero_add,one_mul,
        Real.sqrt_mul (by positivity),← Real.sq_sqrt (H_nonneg m)]
      simp only [Real.sqrt_sq (Real.sqrt_nonneg _),div_eq_mul_inv,mul_inv_rev]
      ring
    _ = (∑ i ∈ range r, 1 / √((i:ℝ)+1)) / √(q:ℝ) / H m := by
      simp only [div_eq_mul_inv,sum_mul]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (H_nonneg m)
      rw [div_le_iff₀ (by positivity)]
      exact (inv_sqrt_sum r).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hr)) (by norm_num))

theorem lower (hm : 0 < m) (hq : 0 < q) :
    2 * (H (min q m) - 2) / H m ≤ defect m q := by
  rw [mul_div_assoc,sub_div,← weight_prefix]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (initial_overlap m hq _ (min_le_left q m)) _) (by norm_num))
      (first_loss hm hq _ (min_le_right q m))

/-- The whole transition for a growing number of copies. Both implications
are uniform in the choice of the positive integers Q(m). -/
theorem limit_iff (Q : ℕ → ℕ) (hq : ∀ᶠ m in atTop, 0 < Q m) (a : ℝ) :
    Tendsto (fun m => defect m (Q m)) atTop (𝓝 (2*a)) ↔
      Tendsto (fun m => H (min (Q m) m) / H m) atTop (𝓝 a) := by
  have negligible := (tendsto_const_nhds (x := (2:ℝ))).div_atTop H_diverges
  constructor
  · intro h
    have half : Tendsto (fun m => defect m (Q m) / 2) atTop (𝓝 a) := by
      simpa using h.div_const 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' half
      (show Tendsto (fun m => defect m (Q m) / 2 + 2 / H m) atTop (𝓝 a) from
        by simpa using half.add negligible) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0,hq] with m hm hq'
      have hu := upper hm hq'
      rw [mul_div_assoc] at hu
      linarith only [hu]
    filter_upwards [eventually_gt_atTop 0,hq] with m hm hq'
    have hl := lower hm hq'
    rw [mul_div_assoc,sub_div] at hl
    linarith only [hl]
  intro h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun m => 2 * (H (min (Q m) m) / H m - 2 / H m)) atTop (𝓝 (2*a)) from
      by simpa using (h.sub negligible).const_mul 2) (h.const_mul 2) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0,hq] with m hm hq'
    rw [← sub_div,← mul_div_assoc]
    exact lower hm hq'
  filter_upwards [eventually_gt_atTop 0,hq] with m hm hq'
  rw [← mul_div_assoc]
  exact upper hm hq'

/-- Vanishing error has an exact growth criterion. The minimum can be
removed because Q(m) ≥ m forces the capped ratio to be one. -/
theorem vanishes_iff (Q : ℕ → ℕ) (hq : ∀ᶠ m in atTop, 0 < Q m) :
    Tendsto (fun m => defect m (Q m)) atTop (𝓝 0) ↔
      Tendsto (fun m => H (Q m) / H m) atTop (𝓝 0) := by
  have h := limit_iff Q hq 0
  rw [mul_zero] at h
  rw [h]
  constructor
  · intro ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds zero_lt_one)] with m hm hlt
    by_cases hj : Q m ≤ m
    · rw [min_eq_left hj]
    rw [min_eq_right (le_of_not_ge hj),div_self (H_pos hm).ne'] at hlt
    exact (lt_irrefl _ hlt).elim
  intro ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun m => div_nonneg (H_nonneg _) (H_nonneg _))
    (Eventually.of_forall fun m => div_le_div_of_nonneg_right
      (H_mono (min_le_left (Q m) m)) (H_nonneg _))

/-- In particular replication by m does not approximate the m-slot
source. The squared distance tends to two. -/
theorem diagonal :
    Tendsto (fun m => defect m m) atTop (𝓝 2) := by
  have h := limit_iff id (eventually_gt_atTop 0) 1
  rw [mul_one] at h
  apply h.mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp [div_self (H_pos hm).ne']

#print axioms copy_arranged
#print axioms weight_unit
#print axioms copy_unit
#print axioms uniform_small
#print axioms harmonic_bound
#print axioms defect_tends_zero
#print axioms distance_tends_zero
#print axioms lower
#print axioms upper
#print axioms limit_iff
#print axioms vanishes_iff
#print axioms diagonal
end
end Graviterra.HarmonicCopy
