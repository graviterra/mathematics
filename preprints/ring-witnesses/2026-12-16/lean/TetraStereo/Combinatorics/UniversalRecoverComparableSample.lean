import TetraStereo.Combinatorics.UniversalRecoverComparable
import TetraStereo.Combinatorics.UniversalRecoverDistanceErase
import TetraStereo.Combinatorics.UniversalRecoverSchedules

/-!
# Schedules for nested periods

A probe is a registered reading at a site. Multiplicity matters. For nested
periods the worst case can concentrate every discrepancy in any one residue
modulo the longer period, even with the complete shorter word specified.
-/
namespace TetraStereo.Combinatorics.Universal.Recover
open Finset

variable {m d p q : ℕ} {L : Fin m → ℕ} {x : ℕ → Bool}

def visits (L : Fin m → ℕ) (q a : ℕ) : ℕ :=
  (univ.filter fun i => L i % q = a).card

def Probes (d p q : ℕ) (L : Fin m → ℕ) : Prop :=
  ∀ x y, Primitive p x → Primitive q y → d ≤ mismatchOn univ (x ∘ L) (y ∘ L)

theorem visits_total (L : Fin m → ℕ) (hq : 0 < q) :
    ∑ a ∈ range q, visits L q a = m := by
  have e := sum_card_fiberwise_eq_card_filter univ (range q) (fun i => L i % q)
  simpa [visits,Nat.mod_lt _ hq] using e

/-- This direction does not require nested periods. If both periods divide
q, every disagreement repeats on a whole residue class modulo q. -/
theorem visits_separate {r : ℕ} {y : ℕ → Bool}
    (h : ∀ a : ℕ, a < q → d ≤ visits L q a) (hq : 0 < q)
    (hx : Word p x) (hy : Word r y) (pq : p ∣ q) (rq : r ∣ q) (ne : x ≠ y) :
    d ≤ mismatchOn univ (x ∘ L) (y ∘ L) := by
  obtain ⟨a,g⟩ := Function.ne_iff.mp ne
  refine (h (a%q) (Nat.mod_lt _ hq)).trans (card_le_card ?_)
  intro i hi
  have e := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change x (L i) ≠ y (L i)
  rwa [hx.1 (L i),hy.1 (L i),← Nat.mod_mod_of_dvd (L i) pq,
    ← Nat.mod_mod_of_dvd (L i) rq,e,Nat.mod_mod_of_dvd a pq,Nat.mod_mod_of_dvd a rq,
    ← hx.1,← hy.1]

theorem probes_at_iff (hx : Word p x) (pq : p ∣ q) (lt : p < q) :
    (∀ y, Primitive q y → d ≤ mismatchOn univ (x ∘ L) (y ∘ L)) ↔
      ∀ a : ℕ, a < q → d ≤ visits L q a := by
  constructor
  · intro h a ha
    have e := h _ (flip_primitive hx pq lt a)
    simpa only [mismatchOn,visits,Function.comp_apply,flip_diff,Nat.mod_eq_of_lt ha] using e
  intro h y hy
  refine visits_separate h (by omega) hx hy.1 pq dvd_rfl ?_
  rintro rfl
  exact lt.not_ge (Nat.le_of_dvd (by have := hx.large; omega) (hy.2 p (hx.shift dvd_rfl)))

theorem probes_iff (hp : 2 ≤ p) (pq : p ∣ q) (lt : p < q) :
    Probes d p q L ↔ ∀ a : ℕ, a < q → d ≤ visits L q a := by
  constructor
  · intro h
    exact (probes_at_iff (word_pulse hp) pq lt).mp (fun y => h _ y (primitive_pulse hp))
  intro h x y hx
  exact (probes_at_iff hx.1 pq lt).mpr h y

theorem probes_min (h : Probes d p q L) (hp : 2 ≤ p) (pq : p ∣ q) (lt : p < q) :
    d*q ≤ m := by
  have e := (probes_iff hp pq lt).mp h
  calc
    d*q = ∑ _ ∈ range q, d := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ range q, visits L q a := sum_le_sum (fun a ha => e a (mem_range.mp ha))
    _ = m := visits_total L (by omega)

theorem visits_step (hq : 0 < q) (a : ℕ) (ha : a < q) (d : ℕ) :
    d ≤ visits (Reading.stepBy (d*q) 1) q a := by
  let f (i : Fin d) : Fin (d*q) := ⟨i.val*q + a,by
    calc
      _ < i.val*q + q := Nat.add_lt_add_left ha _
      _ = (i.val+1)*q := (Nat.succ_mul _ _).symm
      _ ≤ d*q := Nat.mul_le_mul_right _ i.isLt⟩
  have inj : Function.Injective f := by
    intro i j e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel (congrArg Fin.val e)))
  refine le_trans (show d ≤ (univ : Finset (Fin d)).card by simp)
    (card_le_card_of_injOn f ?_ inj.injOn)
  intro i _
  change f i ∈ univ.filter (fun j => Reading.stepBy (d*q) 1 j % q = a)
  simp [Reading.stepBy,f,Nat.add_mod,Nat.mod_eq_of_lt ha]

theorem probes_erasure (e f s : ℕ) :
    (∀ x y, Primitive p x → Primitive q y →
      ¬ MaskedOn univ e f s (x ∘ L) (y ∘ L)) ↔ Probes (e+f+s+1) p q L := by
  unfold Probes
  simp only [masked_on_iff,not_le,Nat.succ_le_iff]

theorem visits_erasure (hp : 2 ≤ p) (pq : p ∣ q) (lt : p < q) (e s : ℕ) :
    (∀ x y, Primitive p x → Primitive q y →
      ¬ MaskedOn univ e e s (x ∘ L) (y ∘ L)) ↔
      ∀ a : ℕ, a < q → 2*e+s+1 ≤ visits L q a := by
  rw [probes_erasure,probes_iff hp pq lt,Nat.two_mul]

assert_kernel_only visits_total
assert_kernel_only visits_separate
assert_kernel_only probes_at_iff
assert_kernel_only probes_iff
assert_kernel_only probes_min
assert_kernel_only visits_step
assert_kernel_only probes_erasure
assert_kernel_only visits_erasure
end TetraStereo.Combinatorics.Universal.Recover
