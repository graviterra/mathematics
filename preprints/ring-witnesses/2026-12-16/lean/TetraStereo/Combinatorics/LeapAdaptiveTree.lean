import TetraStereo.KernelOnly
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Adaptive sampling under adversarial answer errors

An internal node reads an indexed sign. The next node depends only on the
reported answer. A test covers all possible responses with at most e lies,
including a lie at the first site. The depth counts the first read as well.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive

inductive Tree where
  | leaf (p : ℕ)
  | ask (i : ℕ) (no yes : Tree)

open Tree

def depth : Tree → ℕ
  | leaf _ => 0
  | ask _ a b => 1 + max (depth a) (depth b)

def legal (n : ℕ) (seen : List ℕ) : Tree → Bool
  | leaf _ => true
  | ask i a b => decide (i < n) && !(seen.contains i) &&
      legal n (i :: seen) a && legal n (i :: seen) b

/-- A path records the answers chosen by the adversary. -/
inductive Path (x : ℕ → Bool) : Tree → ℕ → ℕ → Prop
  | done (p : ℕ) : Path x (leaf p) 0 p
  | no {i a b e p} : Path x a e p → Path x (ask i a b) (e + if x i then 1 else 0) p
  | yes {i a b e p} : Path x b e p → Path x (ask i a b) (e + if x i then 0 else 1) p

def wins (p : ℕ) (x : ℕ → Bool) : Tree → ℕ → Bool
  | leaf q, _ => p == q
  | ask i a b, e =>
    if x i then wins p x b e && (e == 0 || wins p x a (e-1))
    else wins p x a e && (e == 0 || wins p x b (e-1))

theorem wins_sound {p q k : ℕ} {x : ℕ → Bool} {t : Tree} (h : Path x t k q)
    {e : ℕ} (w : wins p x t e = true) (le : k ≤ e) : q = p := by
  induction h generalizing e with
  | done => exact (beq_iff_eq.mp w).symm
  | @no i a b c r _ ih =>
    cases h : x i
    · simp only [wins,h,Bool.false_eq_true,if_false,Bool.and_eq_true] at w
      exact ih w.1 (by simpa [h] using le)
    · simp [h] at le
      have ne : e ≠ 0 := by omega
      simp [wins,h,ne] at w
      exact ih w.2 (by omega)
  | @yes i a b c r _ ih =>
    cases h : x i
    · simp [h] at le
      have ne : e ≠ 0 := by omega
      simp [wins,h,ne] at w
      exact ih w.2 (by omega)
    · simp only [wins,h,if_true,Bool.and_eq_true] at w
      exact ih w.1 (by simpa [h] using le)

def signal (p : ℕ) (v : List Bool) (j : ℕ) := v.getD (j % p) false

def solves (t : Tree) (e : ℕ) : Prop :=
  ∀ p ∈ [2,3,5,7], ∀ v : List Bool, v.length = p → true ∈ v → false ∈ v →
    ∀ k q, Path (signal p v) t k q → k ≤ e → q = p

def checkWords (f : List Bool → Bool) : ℕ → List Bool → Bool
  | 0, u => !(u.contains true && u.contains false) || f u
  | n+1, u => checkWords f n (true :: u) && checkWords f n (false :: u)

theorem check_sound {f : List Bool → Bool} {n : ℕ} {u : List Bool}
    (h : checkWords f n u = true) (v : List Bool) (s : v.length = n)
    (ht : true ∈ v ++ u) (hf : false ∈ v ++ u) : f (v ++ u) = true := by
  induction n generalizing u v with
  | zero =>
    obtain rfl : v = [] := List.length_eq_zero_iff.mp s
    simp at ht hf
    simpa [checkWords,ht,hf] using h
  | succ n ih =>
    rw [checkWords,Bool.and_eq_true] at h
    have nz : v ≠ [] := by rintro rfl; simp at s
    obtain ⟨w,b,rfl⟩ : ∃ (w : List Bool) (b : Bool), v = w ++ [b] :=
      ⟨v.dropLast,v.getLast nz,(List.dropLast_append_getLast nz).symm⟩
    simp only [List.length_append,List.length_cons,List.length_nil] at s
    simp only [List.append_assoc,List.cons_append,List.nil_append] at ht hf ⊢
    cases b
    · exact ih h.2 w (by omega) ht hf
    · exact ih h.1 w (by omega) ht hf

def check (t : Tree) (e : ℕ) (p : ℕ) : Bool :=
  checkWords (fun v => wins p (signal p v) t e) p []

theorem sound {t : Tree} {e : ℕ} (ok : ∀ p ∈ [2,3,5,7], check t e p = true) :
    solves t e := by
  intro p hp v hv ht hf k q path le
  have c := check_sound (show checkWords (fun u => wins p (signal p u) t e) p [] = true
    from ok p hp) v hv (by simpa) (by simpa)
  exact wins_sound path (by simpa only [List.append_nil] using c) le

assert_kernel_only wins_sound
assert_kernel_only sound
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
