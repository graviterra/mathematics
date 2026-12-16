import TetraStereo.Combinatorics.UniversalRecoverUnpool

/-! # Two time samples from any unlike pair and unlabelled period recovery under damage -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic
open Finset
variable {n : ℕ} [NeZero n] {w v : ZMod n → Bool}

open Defect
variable {p : ℕ} {x : ℕ → Bool}

theorem answer (hp : p ∣ n) (hx : Primitive p x) (a b : ZMod n)
    (ne : register n x a ≠ register n x b) (t : ℕ)
    (ok : p ∣ t+1 ∨ p ∣ t) :
    (register n x (tick a b (t+1)) = register n x a ↔ p ∣ t+1) := by
  constructor
  · intro eq
    rcases ok with yes | no
    · exact yes
    have r := (second_iff (register n x) t).mpr ((echo_primitive hp hx t).mpr no)
    exact (ne (eq.symm.trans (r a b ne))).elim
  intro h
  exact (echo_primitive hp hx (t+1)).mpr h a b ne

theorem two_ticks (hp : p ∣ 210) (pr : p.Prime) (hx : Primitive p x) (a b : ZMod 210)
    (ne : register 210 x a ≠ register 210 x b) :
    let first (t : ℕ) := register 210 x (tick a b t) = register 210 x a
    (first 36 ↔ p = 2 ∨ p = 3) ∧ (first 190 ↔ p = 2 ∨ p = 5) := by
  have h : ∀ r ∈ ([2,3,5,7] : List ℕ), (r ∣ 36 ∨ r ∣ 35) ∧ (r ∣ 190 ∨ r ∣ 189) ∧
      (r ∣ 36 ↔ r = 2 ∨ r = 3) ∧ (r ∣ 190 ↔ r = 2 ∨ r = 5) := by decide
  obtain ⟨u,v,i,j⟩ := h p (prime_210 pr hp)
  exact ⟨(answer hp hx a b ne 35 u).trans i,(answer hp hx a b ne 189 v).trans j⟩

theorem pooled_210 (hp : p ∣ 210) (pr : p.Prime) (hx : Primitive p x)
    (v : ZMod 210 → Bool) (E : Finset (ZMod 210))
    (h : ∀ i, i ∉ E → register 210 x i = v i) (size : E.card ≤ 14) (k : ℕ) :
    oldReturn 210 14 (traffic v) (Nat.gcd 210 k) = true ↔ p ∣ k := by
  have small : ∀ r ∈ ([2,3,5,7] : List ℕ), 2*14 < 210/r := by decide
  exact (all_shifts hp (on_ring hp hx.1).1 h size (small p (prime_210 pr hp)) k).trans
    (echo_primitive hp hx k)

assert_kernel_only answer
assert_kernel_only two_ticks
assert_kernel_only pooled_210
end Intrinsic
end TetraStereo.Combinatorics.Universal.Recover
