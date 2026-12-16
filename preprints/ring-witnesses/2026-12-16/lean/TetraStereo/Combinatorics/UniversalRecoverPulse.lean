import TetraStereo.Combinatorics.UniversalRecoverAdaptiveBase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Adaptive lower bound from two families of translated pulses

A zero reply charges one pulse of each length. Keep such replies until a
shorter pulse is nearly excluded. Follow that shorter pulse thereafter.
Each additional reply charges at most q−1 of the q longer pulses. This
works without coprimality, restrictions on the queries or a prior on phase.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Finset

variable {P : Strategy} {p q a m e s : ℕ}

def spike (p a i : ℕ) := decide (i % p = a)

theorem primitive_spike (hp : 2 ≤ p) (ha : a < p) : Primitive p (spike p a) := by
  have eq : (range p).filter (fun i => spike p a i = true) = {a} := by
    ext i
    rw [mem_filter,mem_range,mem_singleton,spike,decide_eq_true_eq]
    constructor
    · rintro ⟨lt,b⟩
      rwa [Nat.mod_eq_of_lt lt] at b
    rintro rfl
    exact ⟨ha,Nat.mod_eq_of_lt ha⟩
  have w : weight p (spike p a) = 1 := by rw [weight,eq,card_singleton]
  refine ⟨⟨fun i => by simp only [spike,Nat.mod_mod],by omega,by omega⟩,fun t per => ?_⟩
  have eqt : (a+t)%p = a%p := by
    simpa [spike,Nat.mod_eq_of_lt ha] using per a
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' a eqt)

private def cost (q i : ℕ) (b : Bool) (a : ℕ) : ℕ :=
  if some b = some (!(spike q a i)) then 1 else 0

private theorem cost_zero (hq : 0 < q) (i : ℕ) :
    ∑ a ∈ range q, cost q i false a = 1 := by
  have h (a : ℕ) : cost q i false a = if i % q = a then 1 else 0 := by
    by_cases eq : i % q = a <;> simp [cost,spike,eq]
  simp only [h,sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt _ hq))]

private theorem cost_le (hq : 2 ≤ q) (i : ℕ) (b : Bool) :
    ∑ a ∈ range q, cost q i b a ≤ q-1 := by
  have h := cost_zero (by omega : 0 < q) i
  cases b with
  | false => omega
  | true =>
    have eq (a : ℕ) : cost q i false a + cost q i true a = 1 := by
      cases e : spike q a i <;> simp [cost,e]
    have sum : ∑ a ∈ range q, (cost q i false a + cost q i true a) = q := by simp [eq]
    rw [sum_add_distrib] at sum
    omega

private def total (P : Strategy) (q : ℕ) (t : List (Option Bool)) :=
  ∑ a ∈ range q, lies P (spike q a) t

private theorem total_step (P : Strategy) (q : ℕ) (t : List (Option Bool)) (b : Bool) :
    total P q (some b :: t) = total P q t + ∑ a ∈ range q, cost q (P t) b a := by
  simp only [total,lies,sum_add_distrib,cost]

private theorem zeros (P : Strategy) (r k : ℕ) :
    ∃ t : List (Option Bool), t.length = r+k ∧ missing t = r ∧
      ∀ q : ℕ, 0 < q → total P q t = k := by
  induction k with
  | zero =>
    induction r with
    | zero => exact ⟨[],by simp [missing,total,lies]⟩
    | succ r ih =>
      obtain ⟨t,len,er,v⟩ := ih
      refine ⟨none :: t,by simp [len],by simp [missing,er],fun q hq => ?_⟩
      simpa [total,lies] using v q hq
  | succ k ih =>
    obtain ⟨t,len,er,v⟩ := ih
    refine ⟨some false :: t,by simp [len,Nat.add_assoc],by simp [missing,er],fun q hq => ?_⟩
    rw [total_step,v q hq,cost_zero hq]

private theorem follow_spike (P : Strategy) (x : ℕ → Bool) (t : List (Option Bool))
    (hq : 2 ≤ q) (j : ℕ) :
    ∃ u : List (Option Bool), u.length = t.length+j ∧ missing u = missing t ∧
      lies P x u = lies P x t ∧ total P q u ≤ total P q t + j*(q-1) := by
  induction j with
  | zero => exact ⟨t,by simp⟩
  | succ j ih =>
    obtain ⟨u,len,er,c,d⟩ := ih
    refine ⟨some (x (P u)) :: u,by simp [len,Nat.add_assoc],by simp [missing,er],?_,?_⟩
    · cases hx : x (P u) <;> simp [lies,hx,c]
    rw [total_step,Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add d (cost_le hq _ _)

private theorem survives {t : List (Option Bool)} (h : total P q t < q*(e+1)) :
    ∃ a : ℕ, a < q ∧ lies P (spike q a) t ≤ e := by
  by_contra! g
  apply h.not_ge
  calc
    q*(e+1) = ∑ _ ∈ range q, (e+1) := by simp
    _ ≤ total P q t := sum_le_sum (fun a ha => g a (mem_range.mp ha))

private theorem leftover (m s l u : ℕ) (pos : 0 < l) (short : m < l+u+s) :
    m-min s m-min (m-min s m) (l-1) ≤ u := by omega

theorem pulse_overlap (P : Strategy) (hp : 2 ≤ p) (lt : p < q)
    (short : m < p*(e+1)+(q-p)*(e+1)/(q-1)+s) :
    ∃ (a b : ℕ) (t : List (Option Bool)), a < p ∧ b < q ∧ t.length = m ∧
      Fits P e s (spike p a) t ∧ Fits P e s (spike q b) t := by
  let r := min s m
  let k := min (m-r) (p*(e+1)-1)
  let j := m-r-k
  have pos : 0 < p*(e+1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have first : k < p*(e+1) := by unfold k; omega
  have last : j ≤ (q-p)*(e+1)/(q-1) := leftover _ _ _ _ pos short
  have prod := (Nat.mul_le_mul_right (q-1) last).trans (Nat.div_mul_le_self _ _)
  have sum : p*(e+1)+(q-p)*(e+1) = q*(e+1) := by
    rw [← Nat.add_mul,Nat.add_sub_of_le lt.le]
  obtain ⟨t,len,er,v⟩ := zeros P r k
  obtain ⟨a,ha,lo⟩ := survives ((v p (by omega)).trans_lt first)
  obtain ⟨u,len',er',cost',high⟩ := follow_spike P (spike p a) t (by omega : 2 ≤ q) j
  rw [v q (by omega)] at high
  obtain ⟨b,hb,hi⟩ := survives (by omega : total P q u < q*(e+1))
  refine ⟨a,b,u,ha,hb,?_,⟨cost'.le.trans lo,?_⟩,⟨hi,?_⟩⟩ <;> unfold j k r at * <;> omega

theorem pulse_lower (hp : 2 ≤ p) (lt : p < q) (h : Identifies P e s m p q) :
    p*(e+1)+(q-p)*(e+1)/(q-1)+s ≤ m := by
  by_contra! short
  obtain ⟨a,b,t,ha,hb,len,x,y⟩ := pulse_overlap P hp lt short
  exact h t _ _ len (primitive_spike hp ha) (primitive_spike (by omega) hb) x y

theorem pulse_lower_57 (h : Identifies P e s m 5 7) : 5*(e+1)+(e+1)/3+s ≤ m := by
  have le := pulse_lower (by decide) (by decide) h
  omega

theorem pulse_depths_57 (h : Identifies P e s m 5 7) :
    (e = 0 → 5+s ≤ m) ∧ (e = 1 → 10+s ≤ m) ∧ (e = 2 → 16+s ≤ m) ∧
    (e = 3 → 21+s ≤ m) ∧ (e = 4 → 26+s ≤ m) ∧ (e = 5 → 32+s ≤ m) := by
  have := pulse_lower_57 h
  omega

assert_kernel_only primitive_spike
assert_kernel_only pulse_overlap
assert_kernel_only pulse_lower
assert_kernel_only pulse_lower_57
assert_kernel_only pulse_depths_57
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
