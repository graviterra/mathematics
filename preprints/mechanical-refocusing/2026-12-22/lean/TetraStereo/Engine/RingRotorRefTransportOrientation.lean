import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMultiCrossing
import TetraStereo.Engine.RingRotorRefTransportDD

/-! # The optimal orientation bit in the real-root sign test -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

theorem dd_factor {x : ℕ → ℝ} (hx : StrictMono x) (i n : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    dd x i (n+1) (fun j => (x j-c) * f j) =
      dd x (i+1) n f + (x i-c)*dd x i (n+1) f := by
  let s := Finset.range (i+(n+1)+1)
  have hs : ∀ j, i ≤ j → j ≤ i+(n+1) → j ∈ s :=
    fun j _ h => Finset.mem_range.mpr (by omega)
  rw [sub_mul,← add_sub_assoc,← dd_mul hx,
    ← weights_sum _ _ _ _ s hs,← weights_sum x i (n+1) (fun j => x j * f j) s hs,
    ← weights_sum x i (n+1) f s hs,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem monic {x : ℕ → ℝ} (hx : StrictMono x) (i n : ℕ) (t : List ℝ) (h : t.length ≤ n) :
    dd x i n (fun j => Multi.signed (x j) t) = if t.length = n then 1 else 0 := by
  induction t generalizing n i with
  | nil =>
    cases n with
    | zero => simp [Multi.signed,dd]
    | succ n => exact dd_const _ _ _ _ 1 (by simp [Multi.signed])
  | cons c t ih =>
    rw [List.length_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      simp only [Multi.signed,List.map_cons,List.prod_cons,List.length_cons]
      rw [dd_factor hx,show (fun j => (List.map (fun a => x j - a) t).prod) =
        (fun j => Multi.signed (x j) t) from rfl,ih (i+1) n (by omega),ih i (n+1) (by omega),
        if_neg (show t.length ≠ n+1 by omega),mul_zero,add_zero]
      simp

/-- Each alternating subsequence ending at a net loss costs one degree
per selected node, even when the test polynomial vanishes on nodes. -/
theorem obstruction {x : ℕ → ℝ} (hx : StrictMono x) (w : ℝ → ℝ) (t : List ℝ) (n : ℕ)
    (sign : ∀ i ≤ n, (-1:ℝ)^(n-i) * w (x i) < 0)
    (test : ∀ i ≤ n, 0 ≤ w (x i) * Multi.signed (x i) t) : n < t.length := by
  by_contra! h
  let a := n-t.length
  have e : a+t.length = n := by unfold a; omega
  have eq := monic hx a t.length t le_rfl
  rw [if_pos rfl,← weights_sum _ _ _ _ (Finset.Icc a n)
    (fun j hj hk => Finset.mem_Icc.mpr ⟨hj,by omega⟩)] at eq
  have h0 : (∑ j ∈ Finset.Icc a n, weight x a t.length j * Multi.signed (x j) t) ≤ 0 := by
    refine Finset.sum_nonpos fun j hj => ?_
    obtain ⟨ha,hj'⟩ := Finset.mem_Icc.mp hj
    have p := weight_pos hx a t.length j ha (by omega)
    rw [e] at p
    have neg : weight x a t.length j * w (x j) < 0 := by
      have ne := mul_neg_of_pos_of_neg p (sign j hj')
      rw [mul_mul_mul_comm,← sq,← pow_mul,Nat.mul_comm,pow_mul] at ne
      simpa using ne
    have hp := mul_nonpos_of_nonpos_of_nonneg neg.le (test j hj')
    have hw : w (x j) ≠ 0 := fun hz => by
      rw [hz,mul_zero] at neg
      exact lt_irrefl _ neg
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero hw)
    convert hp using 1
    ring
  exact (not_lt_of_ge h0) (eq.symm ▸ one_pos)

assert_kernel_only obstruction
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
