import TetraStereo.Combinatorics.LeapClockEnvelope

/-! # Active prefixes of a deleted prime list -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

/-- Unweighted first returns at window length 2x, normalized on the
threshold scale. -/
def Clocks.plain {ι : Type} (C : Clocks ι) (x : ℝ) :=
  x / (2 * exp x) * ∑ i ∈ C.seen (2*x), (x - C.time i/2)

def avg (q : ℕ → ℕ) (m : ℕ) :=
  (∑ i ∈ Finset.range m, log (q i : ℝ)/2) / (m:ℝ)

theorem ridge_sum (q : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    ridge (avg q) m x = x / (2 * exp x) *
      ∑ i ∈ Finset.range m, (x - log (q i : ℝ)/2) := by
  by_cases z : m = 0
  · simp [z,ridge]
  rw [ridge,avg,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

theorem prefix_envelope {S : Set ℕ} {q : ℕ → ℕ} (inc : StrictMono q)
    (range : Set.range q = {p : ℕ | p.Prime ∧ p ∈ S}) :
    Envelope (primes S).plain (avg q) := by
  classical
  have mem (i : ℕ) : (q i).Prime ∧ q i ∈ S := by
    change q i ∈ {p : ℕ | p.Prime ∧ p ∈ S}
    exact range ▸ Set.mem_range_self i
  let f : ℕ → Keys S := fun i => ⟨q i,mem i⟩
  have inj : Function.Injective f := fun i j e => inc.injective (congrArg Subtype.val e)
  have onto : Function.Surjective f := by
    intro p
    obtain ⟨i,e⟩ := (show p.val ∈ Set.range q by rw [range]; exact p.property)
    exact ⟨i,Subtype.ext e⟩
  let t := fun i => log (q i : ℝ) / 2
  have eq (i) : (primes S).time (f i) / 2 = t i := rfl
  have strict : StrictMono t := by
    intro i j ij
    exact div_lt_div_of_pos_right (Real.log_lt_log (by exact_mod_cast (mem i).1.pos)
      (by exact_mod_cast inc ij)) (by norm_num)
  have tt : Tendsto t atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono inc.id_le tendsto_id))).atTop_div_const (by norm_num)
  have ex (x : ℝ) : ∃ i, x < t i := (tt.eventually (eventually_gt_atTop x)).exists
  let M := fun x => Nat.find (ex x)
  have mf (x : ℝ) (i : ℕ) : i < M x ↔ t i ≤ x := by
    constructor
    · intro hi
      exact le_of_not_gt (Nat.find_min (ex x) hi)
    intro l
    exact strict.lt_iff_lt.mp (l.trans_lt (Nat.find_spec (ex x)))
  have mt : Tendsto M atTop atTop := by
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop (t i)] with x hx
    exact ((mf x i).mpr hx).le
  have active (x : ℝ) : (primes S).plain x = ridge (avg q) (M x) x := by
    rw [ridge_sum,Clocks.plain]
    congr 1
    symm
    apply Finset.sum_bij (fun i _ => f i)
    · intro i hi
      rw [Clocks.mem]
      have l := (mf x i).mp (Finset.mem_range.mp hi)
      rw [← eq] at l
      linarith
    · exact fun _ _ _ _ e => inj e
    · intro p hp
      obtain ⟨i,rfl⟩ := onto p
      rw [Clocks.mem] at hp
      exact ⟨i,Finset.mem_range.mpr ((mf x i).mpr (by rw [← eq]; linarith)),rfl⟩
    exact fun _ _ => rfl
  refine ⟨?_,?_,⟨M,mt,Eventually.of_forall active⟩,?_⟩
  · intro m
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun i _ => div_nonneg ((primes S).pos (f i)).le (by norm_num)
  · intro m x xp
    rw [active x,ridge_sum,ridge_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total m (M x) with sm|lg
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono sm)
        fun i hi _ => sub_nonneg.mpr ((mf x i).mp (Finset.mem_range.mp hi))
    apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.range_mono lg)
    intro i _ hi
    exact sub_nonpos.mpr (le_of_not_ge (
      fun e => hi (Finset.mem_range.mpr ((mf x i).mpr e))))
  let X := fun m : ℕ => t (m-1)
  have xt : Tendsto X atTop atTop := by
    apply tt.comp
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop (i+1)] with m hm
    exact Nat.le_sub_one_of_lt hm
  refine ⟨X,xt,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
  rw [active]
  have lo := (mf (X m) (m-1)).mpr le_rfl
  have hi := _root_.mt (mf (X m) m).mp (not_le.mpr (strict (Nat.sub_lt mp (by decide : 0 < 1))))
  rw [show M (X m) = m by omega]

end
assert_kernel_only ridge_sum
assert_kernel_only prefix_envelope
end TetraStereo.Combinatorics.Universal.Erasure
