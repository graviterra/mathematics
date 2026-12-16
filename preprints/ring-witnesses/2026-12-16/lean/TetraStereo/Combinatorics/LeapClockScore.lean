import TetraStereo.Combinatorics.LeapClockPrimorial

/-! # Obtaining the unrestricted cost asymptotic from score differences

The analytic expansion specifies the difference of scores at full and
zero memory. When G describes the full clock model, this difference is
exactly the sum of its second and later returns. A count by all integers
suffices for the later returns. -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

namespace Clocks
variable {ι : Type} (C : Clocks ι)

/-- Full contrast from all third and later returns, before scaling. -/
def later (L : ℝ) :=
  ∑ i ∈ C.seen (L/2), ∑ j ∈ Finset.range (⌊2*L⌋₊ - 1),
    max (L / C.time i - ((j+1)+2:ℕ)) 0

theorem second_split {L : ℝ} (hl : 1 ≤ L) :
    C.tail L 1 = 2 * (C.doubled.first L / growth L) + L^2 / exp (L/2) * C.later L := by
  have p : 0 < L := by linarith
  have n : 0 < ⌊2*L⌋₊ := Nat.floor_pos.mpr (by linarith)
  have eq (i : ι) :
      (∑ j ∈ Finset.range ⌊2*L⌋₊, (1:ℝ)^(j+1)*max (L/C.time i-(j+2:ℕ)) 0) =
      2 * max (L/C.doubled.time i - 1) 0 +
        ∑ j ∈ Finset.range (⌊2*L⌋₊-1), max (L/C.time i-((j+1)+2:ℕ)) 0 := by
    rw [← Nat.sub_add_cancel n,Finset.sum_range_succ',Nat.add_sub_cancel]
    simp only [one_pow,one_mul,zero_add,Nat.cast_ofNat]
    rw [add_comm,mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 2 by norm_num),mul_zero]
    have v : C.doubled.time i = 2*C.time i := rfl
    rw [v]
    congr 2
    ring
  have f := C.doubled.first_value p
  rw [show C.doubled.seen L = C.seen (L/2) from rfl] at f
  rw [tail,later,Finset.sum_congr rfl (fun i _ => eq i),Finset.sum_add_distrib,
    ← Finset.mul_sum,← f,mul_add,growth]
  field_simp

theorem later_nonneg (L : ℝ) : 0 ≤ C.later L :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem later_bound {L : ℝ} (hl : 0 ≤ L) :
    C.later L ≤ C.count (L/3) * (4*L^2) := by
  have f : (C.seen (L/2)).filter (fun i => C.time i ≤ L/3) = C.seen (L/3) := by
    ext i
    simp only [Finset.mem_filter,C.mem]
    exact and_iff_right_of_imp fun h => by linarith
  have b (i : ι) :
      (∑ j ∈ Finset.range (⌊2*L⌋₊-1), max (L/C.time i-((j+1)+2:ℕ)) 0) ≤
      if C.time i ≤ L/3 then 4*L^2 else 0 := by
    split
    · calc
        _ ≤ ∑ _j ∈ Finset.range (⌊2*L⌋₊-1), 2*L := by
          apply Finset.sum_le_sum
          intro j _
          apply max_le _ (by positivity)
          refine (sub_le_self _ (by positivity)).trans ?_
          rw [div_le_iff₀ (C.pos i)]
          nlinarith only [mul_le_mul_of_nonneg_left (C.lower i) hl]
        _ ≤ _ := by
          rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
          have l : ((⌊2*L⌋₊-1:ℕ) : ℝ) ≤ 2*L :=
            (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
          exact (mul_le_mul_of_nonneg_right l (show 0 ≤ 2*L by positivity)).trans (by linarith)
    rename_i big
    apply Finset.sum_nonpos
    intro j _
    refine max_le (sub_nonpos.mpr ?_) le_rfl
    rw [div_le_iff₀ (C.pos i)]
    push_cast
    nlinarith only [big,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (C.pos i).le]
  have e := Finset.sum_le_sum (s := C.seen (L/2)) (fun i _ => b i)
  rw [← Finset.sum_filter,f,Finset.sum_const,nsmul_eq_mul] at e
  exact e

end Clocks

theorem prime_count_crude (S : Set ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (primes S).count x ≤ 2 * exp x := by
  have h : ((primes S).seen x).card ≤ (Finset.range (⌊exp x⌋₊+1)).card := by
    apply Finset.card_le_card_of_injOn (fun p => p.val)
    · intro p hp
      have t : log (p.val : ℝ) ≤ x := ((primes S).mem p x).mp hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
        ((Real.log_le_iff_le_exp (by exact_mod_cast p.property.1.pos)).mp t)))
    exact Subtype.val_injective.injOn
  rw [Finset.card_range] at h
  apply (Nat.cast_le.mpr h : (primes S).count x ≤ ((⌊exp x⌋₊+1:ℕ) : ℝ)).trans
  push_cast
  linarith only [Nat.floor_le (exp_pos x).le,Real.add_one_le_exp x,hx]

theorem prime_later_zero (S : Set ℕ) :
    Tendsto (fun L => L^2 / exp (L/2) * (primes S).later L) atTop (𝓝 0) := by
  have e := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (tendsto_id.atTop_div_const (show (0:ℝ)<6 by norm_num))).const_mul (8*6^4)
  rw [mul_zero] at e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
  · filter_upwards with L
    exact mul_nonneg (by positivity) ((primes S).later_nonneg L)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L p
  change _ ≤ 8*6^4 * ((L/6)^4 * exp (-(L/6)))
  refine le_trans (mul_le_mul_of_nonneg_left
    (((primes S).later_bound p).trans (mul_le_mul_of_nonneg_right
      (prime_count_crude S (show 0 ≤ L/3 by positivity)) (by positivity))) (by positivity)) ?_
  rw [show -(L/6)=L/3-L/2 by ring,Real.exp_sub]
  exact le_of_eq (by ring)

/-- The only linkage needed between the analytic score expansion and
the complete deterministic signal to avoid a separate prime number theorem. -/
def FullContrast (G : ℝ → ℝ → ℝ) :=
  ∀ᶠ L in atTop, G L 1 - G L 0 = (primes univ).tail L 1

theorem full_contrast_limit {G : ℝ → ℝ → ℝ} {A : ℝ → ℝ} (base : Law G A)
    (full : FullContrast G) :
    Tendsto (fun L => (primes univ).tail L 1) atTop (𝓝 8) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [base (ε/3) (by positivity),full] with L s e
  have l := abs_le.mp (s 0 ⟨le_rfl,zero_le_one⟩)
  have u := abs_le.mp (s 1 ⟨zero_le_one,le_rfl⟩)
  rw [← e,Real.dist_eq,abs_lt]
  constructor <;> linarith only [he,l.1,l.2,u.1,u.2]

theorem full_first_limit {G : ℝ → ℝ → ℝ} {A : ℝ → ℝ} (base : Law G A)
    (full : FullContrast G) :
    Tendsto (fun L => (primes univ).doubled.first L / growth L) atTop (𝓝 (8*(1/2))) := by
  have h := ((full_contrast_limit base full).sub (prime_later_zero univ)).div_const 2
  rw [show ((8:ℝ)-0)/2=8*(1/2) by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L p
  rw [(primes univ).second_split p]
  ring

theorem primorial_of_score {p C : ℕ → ℕ} {G : ℝ → ℝ → ℝ} {A : ℝ → ℝ}
    (inc : StrictMono p) (range : Set.range p = {q : ℕ | q.Prime})
    (cost : ∀ᶠ m in atTop, C m = ∏ i ∈ Finset.range m, p i)
    (base : Law G A) (full : FullContrast G) : PrimorialLaw C :=
  primorial_of_plain inc range cost
    ((primes univ).doubled.plain_of_first (full_first_limit base full))


theorem count_of_score {G : ℝ → ℝ → ℝ} {A : ℝ → ℝ}
    (base : Law G A) (full : FullContrast G) : PrimeCountLaw := by
  let D := (primes univ).doubled
  have h := D.density_of_plain (D.plain_of_first (full_first_limit base full))
  have e := (h.comp (tendsto_id.const_mul_atTop (show (0:ℝ)<2 by norm_num))).div_const 2
  rw [show (4*((1:ℝ)/2))/2=1 by norm_num] at e
  apply e.congr'
  filter_upwards with x
  change (primes univ).count (2*x/2) * (2*x) / exp (2*x/2) / 2 = _
  rw [show 2*x/2=x by ring]
  ring

end
assert_kernel_only Clocks.second_split
assert_kernel_only Clocks.later_bound
assert_kernel_only prime_count_crude
assert_kernel_only prime_later_zero
assert_kernel_only full_contrast_limit
assert_kernel_only full_first_limit
assert_kernel_only primorial_of_score
assert_kernel_only count_of_score
end TetraStereo.Combinatorics.Universal.Erasure
