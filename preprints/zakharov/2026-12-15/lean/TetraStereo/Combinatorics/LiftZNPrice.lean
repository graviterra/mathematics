import TetraStereo.Combinatorics.LiftZNMultiply
import Mathlib.Data.Nat.Bitwise

/-! Encode the result of an ordered pair of affine coordinates by a single dot product. -/
namespace Zakharov.Family.LiftZ.Nineteen
open Eight Ten Face

def tariff (r s p : Q) := (Eight.chart [(1,p)] r s).code

set_option maxHeartbeats 900000 in
theorem tariff_bound (r s p : Q) : tariff r s p ≤ 3000000 := by
  have le (i j : ℤ) : bucket [(1,p)] r s i j ≤ 1 := by
    simp only [bucket,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    split <;> omega
  have h0 := le 3 0
  have h1 := le 2 1
  have h2 := le 1 2
  have h3 := le 0 3
  have h4 := le 2 0
  have h5 := le 1 1
  have h6 := le 0 2
  have h7 := le 1 0
  have h8 := le 0 1
  have h9 := le 0 0
  simp only [tariff,Eight.chart,Facet.code]
  omega

set_option maxHeartbeats 1800000 in
theorem sum_eq (v : Hist) (r s : Q) : value (tariff r s) v = (Eight.chart v r s).code := by
  induction v with
  | nil => simp [value,Eight.chart,Facet.code,bucket]
  | cons p v ih =>
    have step (i j : ℤ) : bucket (p::v) r s i j =
        p.1*bucket [(1,p.2)] r s i j + bucket v r s i j := by
      simp only [bucket,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      split <;> simp
    rw [show value (tariff r s) (p::v) = p.1 * tariff r s p.2 + value (tariff r s) v from rfl,ih]
    simp only [tariff,Eight.chart,Facet.code,step]
    ring

def sites : List Q := (raw 0 0 0 0 0 0 0 0).map Prod.snd

theorem fast_eq (v : Hist) (r s : Q) (massv : mass v = 19) (shape : v.map Prod.snd = sites)
    (b : (Eight.chart v r s).Bounded) :
    fast (factor v) (inverse (tariff r s) sites) = (Eight.chart v r s).code := by
  have l : v.length = 20 := by
    rw [← List.length_map (f := Prod.snd),shape]
    rfl
  rw [← shape,← sum_eq]
  apply center_digit (tariff_bound r s) _ massv l
  rw [sum_eq]
  unfold Facet.Bounded at b
  unfold Facet.code radix
  omega

def presence : Hist → ℕ
| [] => 0
| p::ps => Nat.bit (p.1 != 0) (presence ps)

def forbidden (q : Q) : List Q → ℕ
| [] => 0
| p::ps => Nat.bit (!(decide (0 ≤ dot p q ∧ dot p q ≤ 3))) (forbidden q ps)

theorem admissible (v : Hist) (q : Q)
    (h : v.all (fun p => p.1 == 0 || decide (0 ≤ dot p.2 q ∧ dot p.2 q ≤ 3))) :
    presence v &&& forbidden q (v.map Prod.snd) = 0 := by
  induction v with
  | nil => simp [presence,forbidden]
  | cons p v ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [presence,List.map_cons,forbidden,Nat.land_bit,ih h.2]
    rcases Bool.or_eq_true_iff.mp h.1 with e|e
    · rw [beq_iff_eq.mp e]
      simp
    · simp [e]

assert_kernel_only fast_eq
assert_kernel_only admissible
end Zakharov.Family.LiftZ.Nineteen
