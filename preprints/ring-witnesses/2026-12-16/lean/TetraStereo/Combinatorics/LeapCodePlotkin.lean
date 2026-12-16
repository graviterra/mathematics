import TetraStereo.Combinatorics.LeapCodeDamage

/-!
# Distance optimality against all binary codes of the same length

Double count ordered pairs separated at a coordinate. Competitors can
repeat coordinates and need not be balanced or linear.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode

open Finset Nat

variable {W : Finset ℕ} {q d n : ℕ}

private theorem column_bound (w : W.card = 2*q) (b : ℕ → Bool) :
    (∑ p ∈ W, ∑ r ∈ W, if b p ≠ b r then 1 else 0) ≤ 2*(q*q) := by
  let X := W.filter (fun x => b x = true)
  let Y := W.filter (fun x => ¬ b x = true)
  have size : X.card + Y.card = 2*q :=
    (card_filter_add_card_filter_not (s := W) (fun x => b x = true)).trans w
  have e (p : ℕ) : (∑ r ∈ W, if b p ≠ b r then 1 else 0) =
      if b p = true then Y.card else X.card := by
    rw [sum_boole,Nat.cast_id]
    by_cases e : b p = true
    · rw [if_pos e]
      congr 1
      ext r
      cases hr : b r <;> simp [Y,e,hr]
    rw [if_neg e]
    congr 1
    ext r
    cases hr : b r <;> simp [X,Bool.eq_false_of_not_eq_true e,hr]
  simp_rw [e]
  rw [sum_ite,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  change X.card * Y.card + Y.card * X.card ≤ _
  have : X.card * Y.card ≤ q*q := by
    nlinarith [sq_nonneg (X.card : ℤ),sq_nonneg ((X.card : ℤ) - Y.card)]
  rw [Nat.mul_comm Y.card,Nat.two_mul]
  exact Nat.add_le_add this this

variable {ι : Type} {I : Finset ι}

/-- The ordered-pair form of the binary Plotkin bound. -/
theorem plotkin (pos : 0 < q) (w : W.card = 2*q) (code : ι → ℕ → Bool)
    (sep : ∀ p ∈ W, ∀ r ∈ W, p ≠ r → d ≤ (I.filter fun i => code i p ≠ code i r).card) :
    (2*q-1)*d ≤ I.card*q := by
  let D (p r : ℕ) := ∑ i ∈ I, if code i p ≠ code i r then 1 else 0
  have row (p : ℕ) (hp : p ∈ W) : (2*q-1)*d ≤ ∑ r ∈ W, D p r := by
    calc
      _ = ∑ _ ∈ W.erase p, d := by rw [sum_const,smul_eq_mul,card_erase_of_mem hp,w]
      _ ≤ ∑ r ∈ W.erase p, D p r := by
        refine sum_le_sum (fun r hr => ?_)
        obtain ⟨ne,m⟩ := mem_erase.mp hr
        simpa only [D,sum_boole,Nat.cast_id] using sep p hp r m ne.symm
      _ ≤ _ := sum_le_sum_of_subset (erase_subset _ _)
  have b : (2*q)*((2*q-1)*d) ≤ (2*q)*(I.card*q) := by
    calc
      _ = ∑ _ ∈ W, (2*q-1)*d := by rw [sum_const,smul_eq_mul,w]
      _ ≤ ∑ p ∈ W, ∑ r ∈ W, D p r := sum_le_sum row
      _ = ∑ i ∈ I, ∑ p ∈ W, ∑ r ∈ W, if code i p ≠ code i r then 1 else 0 := by
        unfold D
        simp_rw [sum_comm (s := W) (t := I)]
      _ ≤ ∑ _ ∈ I, 2*(q*q) := sum_le_sum (fun i _ => column_bound w (code i))
      _ = _ := by rw [sum_const,smul_eq_mul]; ring
  exact Nat.le_of_mul_le_mul_left b (by omega)

theorem distance_identity (pos : 0 < q) :
    (2*q-1).choose (q-1) * q = (2*q-1) * (2*q-2).choose (q-1) := by
  have h := Nat.choose_mul_succ_eq (2*q-2) (q-1)
  rw [show 2*q-2+1 = 2*q-1 by omega,show 2*q-1-(q-1) = q by omega] at h
  rw [← h,Nat.mul_comm]

theorem optimal_length (pos : 0 < q) (w : W.card = 2*q)
    (len : I.card = (2*q-1).choose (q-1)) (code : ι → ℕ → Bool)
    (sep : ∀ p ∈ W, ∀ r ∈ W, p ≠ r → d ≤ (I.filter fun i => code i p ≠ code i r).card) :
    d ≤ (2*q-2).choose (q-1) := by
  have b := plotkin pos w code sep
  rw [len,distance_identity pos] at b
  exact Nat.le_of_mul_le_mul_left b (by omega)

/-- Even adding one arbitrary bit cannot improve the minimum distance. -/
theorem optimal_extra (pos : 1 < q) (w : W.card = 2*q)
    (len : I.card = (2*q-1).choose (q-1) + 1) (code : ι → ℕ → Bool)
    (sep : ∀ p ∈ W, ∀ r ∈ W, p ≠ r → d ≤ (I.filter fun i => code i p ≠ code i r).card) :
    d ≤ (2*q-2).choose (q-1) := by
  have pq : 0 < q := by omega
  have b := plotkin pq w code sep
  rw [len,Nat.add_mul,distance_identity pq,Nat.one_mul] at b
  by_contra! h
  have l := Nat.mul_le_mul_left (2*q-1) (show (2*q-2).choose (q-1)+1 ≤ d from h)
  rw [Nat.mul_add,Nat.mul_one] at l
  omega

theorem runner_code [NeZero n] (hn : 3 ≤ n) (w : n.primeFactors.card = 2*q)
    (pos : 1 < q) {S : Finset ℕ} (h : MinimalFailure n q S)
    (size : S.card + q = n.primeFactors.card.choose q) {a : ℕ} (ha : a ∈ n.primeFactors) :
    ∃ B ∈ S.image (missed n), B.card = q+1 ∧
      let E := insert B (cuts n.primeFactors q (S.image (missed n)) a)
      E.card = (2*q-1).choose (q-1) + 1 ∧
      ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
        dist E p r = (2*q-2).choose (q-1) + bit B p r := by
  have b : q < threshold q := by
    rcases (show 2 ≤ q by omega).eq_or_lt with e|l
    · rw [← e]; decide
    rw [threshold_large (by omega)]
    omega
  obtain ⟨len,sep⟩ := before_loss_code hn w pos h (by omega) ha
  obtain ⟨k,hk,sz,_⟩ := runner_up hn w pos h size
  have no : missed n k ∉ cuts n.primeFactors q (S.image (missed n)) a := by
    intro e
    have := (mem_powersetCard.mp (mem_filter.mp e).1).2
    omega
  refine ⟨_,mem_image_of_mem _ hk,sz,?_,?_⟩
  · rw [card_insert_of_notMem no,len]
  intro p hp r hr ne
  rw [dist_insert p r no,sep p hp r hr ne]

assert_kernel_only plotkin
assert_kernel_only distance_identity
assert_kernel_only optimal_length
assert_kernel_only optimal_extra
assert_kernel_only runner_code

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode
