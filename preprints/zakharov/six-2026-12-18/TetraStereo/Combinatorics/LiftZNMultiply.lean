import TetraStereo.Combinatorics.LiftZBuckets

/-!
Multiplication of two integer polynomials evaluated at a large radix.
Reversing one of the factors puts the dot product at the central digit.
The explicit remainder bound excludes carries from lower positions.
-/
namespace Zakharov.Family.LiftZ.Nineteen
open Eight Ten Face

def radix : ℕ := 1073741824
def factor (v : Hist) := v.foldr (fun x t => x.1 + radix*t) 0

def inverse (cost : Q → ℕ) : List Q → ℕ
| [] => 0
| x::xs => cost x * radix^xs.length + inverse cost xs

def value (cost : Q → ℕ) (v : Hist) := (v.map fun p => p.1 * cost p.2).sum
def mass (v : Hist) := (v.map Prod.fst).sum

variable {cost : Q → ℕ}

theorem inv_bound (hc : ∀ q, cost q ≤ 3000000) (l : List Q) :
    inverse cost l * radix ≤ 4000000 * radix^l.length := by
  induction l with
  | nil => simp [inverse]
  | cons x xs ih =>
    have z := Nat.mul_le_mul_right (radix^xs.length*radix) (hc x)
    rw [List.length_cons,pow_succ,inverse,add_mul,mul_assoc]
    unfold radix at *
    omega

set_option maxHeartbeats 1100000 in
theorem split_digits (hc : ∀ q, cost q ≤ 3000000) (v : Hist) :
    ∃ a b : ℕ,
      factor v * inverse cost (v.map Prod.snd) * radix =
        (a*radix + value cost v) * radix^v.length + b ∧
      b*radix ≤ mass v * 4000000 * radix^v.length := by
  induction v with
  | nil => exact ⟨0,0,by simp [factor,inverse,value,mass]⟩
  | cons p v ih =>
    obtain ⟨a,b,e,h⟩ := ih
    let t := inverse cost (v.map Prod.snd)
    refine ⟨a+factor v * cost p.2, b*radix+p.1*t*radix,?_,?_⟩
    · rw [List.map_cons,inverse,List.length_map,List.length_cons,pow_succ]
      rw [show factor (p::v) = p.1+radix*factor v from rfl,
          show value cost (p::v) = p.1*cost p.2 + value cost v from rfl]
      unfold t
      linear_combination (norm := ring) radix*e
    · have r := inv_bound hc (v.map Prod.snd)
      rw [List.length_map] at r
      rw [show mass (p::v) = p.1 + mass v from rfl,List.length_cons,pow_succ]
      unfold t
      calc
        _ = (b*radix + p.1 * (inverse cost (v.map Prod.snd) * radix)) * radix := by ring
        _ ≤ (mass v * 4000000 * radix^v.length +
          p.1 * (4000000 * radix^v.length)) * radix :=
          Nat.mul_le_mul_right _ (Nat.add_le_add h (Nat.mul_le_mul_left _ r))
        _ = _ := by ring

def fast (x y : ℕ) := (x*y*radix / radix^20) % radix

theorem center_digit (hc : ∀ q, cost q ≤ 3000000) (v : Hist) (hm : mass v = 19)
    (hl : v.length = 20) (hq : value cost v < radix) :
    fast (factor v) (inverse cost (v.map Prod.snd)) = value cost v := by
  obtain ⟨a,b,e,h⟩ := split_digits hc v
  rw [hl] at e h
  rw [hm] at h
  have small : b < radix^20 := by unfold radix at *;norm_num at h ⊢;omega
  have gt : 0 < radix^20 := by decide
  unfold fast
  rw [e,Nat.add_comm _ b,Nat.mul_comm _ (radix^20),Nat.add_mul_div_left _ _ gt,
    Nat.div_eq_of_lt small,zero_add,Nat.add_mod,Nat.mul_mod_left,zero_add,
    Nat.mod_mod,Nat.mod_eq_of_lt hq]

assert_kernel_only center_digit
end Zakharov.Family.LiftZ.Nineteen
