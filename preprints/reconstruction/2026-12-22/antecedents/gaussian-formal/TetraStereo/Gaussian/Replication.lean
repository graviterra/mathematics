import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Harmonic replication and simultaneous passage to the limit

Indices start at zero. A copied sequence repeats each coefficient in a block
of length q, scaling by the square root of q. Both lists are zero extended.
-/

noncomputable section
open Filter Finset Topology
namespace Gaussian.Replication

def harmonic (N : ℕ) : ℝ := ∑ i ∈ range N, (1 / (i + 1) : ℝ)

theorem harmonic_pos {N : ℕ} (hN : 0 < N) : 0 < harmonic N := by
  exact sum_pos (fun i _ => by positivity) (nonempty_range_iff.mpr hN.ne')

theorem harmonic_diverges : Tendsto harmonic atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

def weight (N i : ℕ) : ℝ :=
  if i < N then Real.sqrt ((1 / (i + 1)) / harmonic N) else 0

def copied (N q i : ℕ) : ℝ := weight N (i / q) / Real.sqrt q

def errorSq (N q : ℕ) : ℝ :=
  ∑ i ∈ range (q * N), (copied N q i - weight N i) ^ 2

theorem weight_nonneg (N i : ℕ) : 0 ≤ weight N i := by
  unfold weight
  split <;> positivity

theorem weight_sq {N i : ℕ} (hi : i < N) :
    weight N i ^ 2 = (1 / (i + 1)) / harmonic N := by
  have h := harmonic_pos (Nat.zero_lt_of_lt hi)
  rw [weight, if_pos hi, Real.sq_sqrt (by positivity)]

theorem weight_prefix {N k : ℕ} (hk : k ≤ N) :
    ∑ i ∈ range k, weight N i ^ 2 = harmonic k / harmonic N := by
  rw [harmonic, div_eq_mul_inv _ (harmonic N), sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [weight_sq ((mem_range.mp hi).trans_le hk), div_eq_mul_inv _ (harmonic N)]

theorem normalized {N : ℕ} (hN : 0 < N) :
    ∑ i ∈ range N, weight N i ^ 2 = 1 := by
  rw [weight_prefix le_rfl, div_self (harmonic_pos hN).ne']

theorem normalized_padded {N M : ℕ} (hN : 0 < N) (hM : N ≤ M) :
    ∑ i ∈ range M, weight N i ^ 2 = 1 := by
  rw [← normalized hN]
  symm
  refine sum_subset (range_mono hM) fun i _ hi => ?_
  simp [weight, show ¬ i < N from fun h => hi (mem_range.mpr h)]

theorem copied_prefix (N k : ℕ) {q : ℕ} (hq : 0 < q) :
    ∑ i ∈ range (q * k), copied N q i ^ 2 = ∑ i ∈ range k, weight N i ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    calc
      _ = ∑ _i ∈ range q, weight N k ^ 2 / q := by
        refine sum_congr rfl fun i hi => ?_
        rw [copied, Nat.mul_add_div hq, Nat.div_eq_of_lt (mem_range.mp hi),
          Nat.add_zero, div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      _ = _ := by
        have h : (q : ℝ) ≠ 0 := by positivity
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ h]

theorem copied_le {N i q : ℕ} (hq : 0 < q) (hi : i < N) :
    copied N q i ≤ weight N i := by
  have hH := harmonic_pos (Nat.zero_lt_of_lt hi)
  have hiq : i / q < N := (Nat.div_le_self i q).trans_lt hi
  have h : (i : ℝ) + 1 ≤ (↑(i / q) + 1 : ℝ) * q := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (i / q))
  have hs : copied N q i ^ 2 ≤ weight N i ^ 2 := by
    rw [copied, div_pow, Real.sq_sqrt (Nat.cast_nonneg q), weight_sq hiq,
      weight_sq hi, div_right_comm]
    rw [div_div (1 : ℝ) (↑(i / q) + 1) q]
    exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity) h) hH.le
  nlinarith [weight_nonneg N i]

/-- Equation (5) before taking limits. -/
theorem errorSq_bound {N q : ℕ} (hN : 0 < N) (hq : 0 < q) :
    errorSq N q ≤ 2 * (1 - harmonic (N / q) / harmonic N) := by
  have hM : N ≤ q * N := Nat.le_mul_of_pos_left N hq
  have hsmall : q * (N / q) ≤ N := Nat.mul_div_le N q
  have hinner : harmonic (N / q) / harmonic N ≤
      ∑ i ∈ range (q * N), copied N q i * weight N i := by
    rw [← weight_prefix (Nat.div_le_self N q), ← copied_prefix N (N / q) hq]
    refine le_trans (b := ∑ i ∈ range (q * (N / q)), copied N q i * weight N i)
      (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg
        (range_mono (hsmall.trans hM)) fun i _ _ => ?_)
    · rw [sq]
      exact mul_le_mul_of_nonneg_left (copied_le hq ((mem_range.mp hi).trans_le hsmall))
        (div_nonneg (weight_nonneg _ _) (Real.sqrt_nonneg _))
    · exact mul_nonneg (div_nonneg (weight_nonneg _ _) (Real.sqrt_nonneg _)) (weight_nonneg _ _)
  unfold errorSq
  simp_rw [sub_sq, mul_assoc (2 : ℝ)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, copied_prefix N N hq,
    normalized hN, normalized_padded hN hM]
  linarith

theorem harmonic_tail {q : ℕ} (hq : 0 < q) (N : ℕ) :
    harmonic N - harmonic (N / q) ≤ q := by
  let k := N / q
  have hk : k ≤ N := Nat.div_le_self _ _
  have h : N < (k + 1) * q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self k)
  have hd : (↑(N - k) : ℝ) ≤ ((k : ℝ) + 1) * q := by
    exact_mod_cast (Nat.sub_le N k).trans h.le
  change harmonic N - harmonic k ≤ q
  unfold harmonic
  conv_lhs => lhs; arg 1; rw [← Nat.add_sub_of_le hk]
  rw [sum_range_add, add_sub_cancel_left]
  calc
    _ ≤ ∑ _i ∈ range (N - k), (1 / (k + 1) : ℝ) := by
      refine sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      linarith [(Nat.cast_nonneg (α := ℝ) i)]
    _ ≤ (q : ℝ) := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one,
        div_le_iff₀ (by positivity), mul_comm]
      exact hd

theorem errorSq_tendsto {q : ℕ} (hq : 0 < q) :
    Tendsto (fun N => errorSq N q) atTop (𝓝 0) := by
  have hb : Tendsto (fun N => 2 * (q : ℝ) / harmonic N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop harmonic_diverges
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun N => sum_nonneg fun _ _ => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine (errorSq_bound hN hq).trans ?_
  have hp := harmonic_pos hN
  rw [← div_self hp.ne', ← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (harmonic_tail hq N)
    (by norm_num)) hp.le

/-- This is the largest coefficient, even with the padded indices. -/
theorem weight_le_first (N i : ℕ) : weight N i ≤ weight N 0 := by
  by_cases hi : i < N
  · have hN := Nat.zero_lt_of_lt hi
    rw [weight, if_pos hi, weight, if_pos hN]
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le
      (by positivity) (by simp)) (harmonic_pos hN).le
  · rw [weight, if_neg hi]
    exact weight_nonneg _ _

theorem first_tendsto : Tendsto (fun N => weight N 0) atTop (𝓝 0) := by
  have h : Tendsto (fun N => 1 / harmonic N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop harmonic_diverges
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp [weight, hN]

/-- For the Lindeberg sum, tail r denotes E[L² 1{|L| > r}].
The finite second moment enters via the decay of this function. -/
theorem lindeberg (tail : ℝ → ℝ) (hn : ∀ r, 0 ≤ tail r)
    (hm : Antitone tail) (ht : Tendsto tail atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun N => ∑ i ∈ range N, weight N i ^ 2 * tail (ε / weight N i))
      atTop (𝓝 0) := by
  have hp {N i : ℕ} (hi : i < N) : 0 < weight N i := by
    have hH := harmonic_pos (Nat.zero_lt_of_lt hi)
    rw [weight, if_pos hi]
    positivity
  have h0 : Tendsto (fun N => weight N 0) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨first_tendsto, (eventually_gt_atTop 0).mono fun _ h => hp h⟩
  have hlim : Tendsto (fun N => ε / weight N 0) atTop atTop := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_const_mul_atTop_of_pos he).mpr (tendsto_inv_nhdsGT_zero.comp h0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.comp hlim)
    (Eventually.of_forall fun N => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hn _)) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  calc
    _ ≤ ∑ i ∈ range N, weight N i ^ 2 * tail (ε / weight N 0) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (hm (div_le_div_of_nonneg_left he.le (hp (mem_range.mp hi)) (weight_le_first N i)))
        (sq_nonneg _)
    _ = _ := by rw [← sum_mul, normalized hN, one_mul]; rfl

/-- The cut comparison for one column. A deterministic column uses zero
as its margin function, since its two cuts agree at every stage. -/
theorem cut_tendsto (cut distSq margin : ℕ → ℝ)
    (hn : ∀ N, 0 ≤ cut N) (hd : Tendsto distSq atTop (𝓝 0))
    (hm : Tendsto margin atTop (𝓝 0)) (radius : ℕ → ℝ)
    (hb : ∀ N k, cut N ≤ margin k + distSq N / (radius k) ^ 2)
    (hr : ∀ k, 0 < radius k) :
    Tendsto cut atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ he => Eventually.of_forall fun N => he.trans_le (hn N), ?_⟩
  intro b hb'
  obtain ⟨k, hk⟩ := (hm.eventually (gt_mem_nhds hb')).exists
  have h : Tendsto (fun N => margin k + distSq N / (radius k) ^ 2)
      atTop (𝓝 (margin k)) := by
    have hpos := hr k
    simpa using ((hd.div_const (radius k ^ 2)).const_add (margin k))
  exact (h.eventually (gt_mem_nhds hk)).mono fun N hN => (hb N k).trans_lt hN

/-- Heterogeneous copy counts are allowed, one fixed count per source.
The finite coefficient isometry and the two-flag cut and rank comparisons
are supplied by the model. No uniformity across replication tests is used. -/
theorem rank_tendsto {I J : Type*} [Fintype I] [Fintype J]
    (q : J → ℕ) (hq : ∀ j, 0 < q j) (energy : I → J → ℝ)
    (cut margin radius : I → ℕ → ℝ) (rankGap : ℕ → ℝ)
    (hn : ∀ i N, 0 ≤ cut i N) (hm : ∀ i, Tendsto (margin i) atTop (𝓝 0))
    (hr : ∀ i k, 0 < radius i k)
    (hb : ∀ i N k, cut i N ≤ margin i k +
      (∑ j, energy i j * errorSq N (q j)) / (radius i k) ^ 2)
    (hgap : ∀ N, |rankGap N| ≤ ∑ i, cut i N) :
    Tendsto rankGap atTop (𝓝 0) := by
  have hc (i : I) : Tendsto (cut i) atTop (𝓝 0) := by
    refine cut_tendsto _ (fun N => ∑ j, energy i j * errorSq N (q j)) _
      (hn i) ?_ (hm i) _ (hb i) (hr i)
    simpa using tendsto_finset_sum univ
      (fun j _ => (errorSq_tendsto (hq j)).const_mul (energy i j))
  have hsum : Tendsto (fun N => ∑ i, cut i N) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum univ (fun i _ => hc i)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => abs_nonneg _) hgap

/-- One cluster point, simultaneously for every continuous rank expression
whose limit exists. This includes the coordinate differences for (O7),
the cut pair coordinates for (O3), and exact polynomial box identities. -/
theorem joint_limit {ι : Type*} {C : Set (ι → ℝ)} (hC : IsCompact C)
    (tables : ℕ → ι → ℝ) (hm : ∀ N, tables N ∈ C) :
    ∃ t ∈ C, MapClusterPt t atTop tables ∧
      ∀ (f : (ι → ℝ) → ℝ) (a : ℝ), Continuous f →
        Tendsto (fun N => f (tables N)) atTop (𝓝 a) → f t = a := by
  obtain ⟨t, ht, hc⟩ := hC.exists_mapClusterPt (u := tables) (f := atTop)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hm)))
  refine ⟨t, ht, hc, fun f _ hf hl => ?_⟩
  exact eq_of_nhds_neBot ((hc.continuousAt_comp hf.continuousAt).clusterPt.mono hl).neBot


/-- Two upper cuts disagree exactly when their threshold indicators differ. -/
def mismatch (b x y : ℝ) : ℝ :=
  |(if b ≤ x then (1 : ℝ) else 0) - (if b ≤ y then 1 else 0)|

def band (b r x : ℝ) : ℝ := if |x - b| ≤ r then 1 else 0

theorem mismatch_le {b x y r : ℝ} (hr : 0 < r) :
    mismatch b x y ≤ band b r x + (x - y) ^ 2 / r ^ 2 := by
  have hn : 0 ≤ (x - y) ^ 2 / r ^ 2 := by positivity
  have hb : 0 ≤ band b r x := by unfold band; split <;> norm_num
  have h1 (h : |x - b| ≤ |x - y|) :
      1 ≤ band b r x + (x - y) ^ 2 / r ^ 2 := by
    unfold band
    split
    · exact le_add_of_nonneg_right hn
    · rw [zero_add, le_div_iff₀ (by positivity), one_mul]
      exact sq_le_sq.mpr (by rw [abs_of_pos hr]; exact le_trans (by linarith) h)
  unfold mismatch
  split <;> split
  · simpa using add_nonneg hb hn
  · rw [sub_zero, abs_one]
    apply h1
    rw [abs_of_nonneg (show 0 ≤ x - b by linarith)]
    exact le_trans (by linarith) (le_abs_self (x - y))
  · rw [zero_sub, abs_neg, abs_one]
    apply h1
    rw [abs_of_nonpos (show x - b ≤ 0 by linarith)]
    exact le_trans (by linarith) (neg_le_abs (x - y))
  · simpa using add_nonneg hb hn

open MeasureTheory in
/-- Integrate the comparison in the joint two-flag law. The integrability
hypotheses hold for measurable cuts of a finite law with finite second moments. -/
theorem two_flag_cut {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (b : ℝ) {r : ℝ} (hr : 0 < r)
    (hm : Integrable (fun x => mismatch b (X x) (Y x)) μ)
    (hb : Integrable (fun x => band b r (X x)) μ)
    (hd : Integrable (fun x => (X x - Y x) ^ 2) μ) :
    (∫ x, mismatch b (X x) (Y x) ∂μ) ≤ (∫ x, band b r (X x) ∂μ) +
      (∫ x, (X x - Y x) ^ 2 ∂μ) / r ^ 2 := by
  rw [← integral_div, ← integral_add hb (hd.div_const _)]
  exact integral_mono hm (hb.add (hd.div_const _)) (fun _ => mismatch_le hr)

/-- Rank bounds alone give the compact product, for arbitrarily many tests. -/
theorem bounded_joint_limit {ι : Type*} (cap : ι → ℝ)
    (tables : ℕ → ι → ℝ) (hm : ∀ N i, tables N i ∈ Set.Icc 0 (cap i)) :
    ∃ t ∈ Set.pi Set.univ (fun i => Set.Icc 0 (cap i)), MapClusterPt t atTop tables ∧
      ∀ (f : (ι → ℝ) → ℝ) (a : ℝ), Continuous f →
        Tendsto (fun N => f (tables N)) atTop (𝓝 a) → f t = a :=
  joint_limit (isCompact_univ_pi fun _ => isCompact_Icc) tables (fun N i _ => hm N i)

#print axioms normalized
#print axioms errorSq_bound
#print axioms errorSq_tendsto
#print axioms lindeberg
#print axioms two_flag_cut
#print axioms rank_tendsto
#print axioms bounded_joint_limit
end Gaussian.Replication
