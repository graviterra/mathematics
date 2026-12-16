import TetraStereo.Combinatorics.UniversalRecoverCertificate
import TetraStereo.Combinatorics.UniversalRecoverQuestion
import TetraStereo.Combinatorics.UniversalRecoverAdaptive
import TetraStereo.Combinatorics.UniversalRecoverVote
import TetraStereo.Combinatorics.UniversalRecoverPulse
import TetraStereo.Combinatorics.UniversalRecoverDecoder

/-! # Fixed and adaptive recovery of every allowed period from noisy readings -/
namespace TetraStereo.Combinatorics.Universal.Recover


open Finset Defect Intrinsic
namespace Adaptive
variable {n p e s : ℕ} {A : Set ℕ} {x : ℕ → Bool}

def identifiesAll (P : Strategy) (A : Set ℕ) (e s m : ℕ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Identifies P e s m i j

theorem period_mod (hx : Word p x) (pn : p ∣ n) (i : ℕ) : x i = x (i%n) := by
  rw [hx.1 (i%n),Nat.mod_mod_of_dvd _ pn,← hx.1 i]

theorem least_adaptive (hp : 2 ≤ p) (pa : p ∈ A) (na : n ∈ A)
    (lt : p < n) (div : ∀ r ∈ A, r ∣ n) (e s : ℕ) :
    IsLeast {m | ∃ P, identifiesAll P A e s m} (n*(e+1)+e+s) := by
  constructor
  · obtain ⟨P,h⟩ := upper n e s (by omega)
    refine ⟨P,?_⟩
    intro i hi j hj ne t u v len hu hv a b
    have eq := h t len.ge u v (period_mod hu.1 (div i hi)) (period_mod hv.1 (div j hj)) a b
    exact ne (hu.unique (eq.symm ▸ hv))
  rintro m ⟨P,h⟩
  exact lower hp (div p pa) lt (h p pa n na lt.ne)

theorem adaptive_210 (e s : ℕ) :
    IsLeast {m | ∃ P, identifiesAll P (divisors 210) e s m} (210*(e+1)+e+s) :=
  least_adaptive (p := 2) (A := divisors 210) (n := 210)
    (by decide) ⟨by decide,by decide⟩ ⟨by decide,dvd_rfl⟩ (by decide) (fun _ a => a.2) e s

variable [NeZero n]

def returnTimes (n : ℕ) [NeZero n] (x : ℕ → Bool) :=
  (range (n+1)).filter fun t => 0 < t ∧ checkShift (register n x) t = true

/-- First positive common return. For the application every candidate divides n. -/
def firstReturn (n : ℕ) [NeZero n] (x : ℕ → Bool) :=
  if h : (returnTimes n x).Nonempty then (returnTimes n x).min' h else 0

theorem first_exact (pn : p ∣ n) (hx : Primitive p x) : firstReturn n x = p := by
  have spec (k : ℕ) : k ∈ returnTimes n x ↔ k < n+1 ∧ 0 < k ∧ p ∣ k := by
    rw [returnTimes,mem_filter,mem_range,checkShift_iff,echo_primitive pn hx]
  have big := hx.1.large
  have ok := (spec p).mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (NeZero.pos n) pn),by omega,dvd_rfl⟩
  have h : (returnTimes n x).Nonempty := ⟨p,ok⟩
  rw [firstReturn,dif_pos h]
  obtain ⟨_,pos,dv⟩ := (spec _).mp (min'_mem _ h)
  exact le_antisymm (min'_le _ p ok) (Nat.le_of_dvd pos dv)

theorem readout (pn : p ∣ n) (hx : Primitive p x) {t : List (Option Bool)}
    (len : n*(e+1)+e+s ≤ t.length) (fit : Fits (policy n e) e s x t) :
    firstReturn n (decode n e t) = p := by
  rw [recover_word (NeZero.pos n) (period_mod hx.1 pn) len fit,first_exact pn hx]

assert_kernel_only period_mod
assert_kernel_only least_adaptive
assert_kernel_only adaptive_210
assert_kernel_only first_exact
assert_kernel_only readout
end Adaptive
end TetraStereo.Combinatorics.Universal.Recover
