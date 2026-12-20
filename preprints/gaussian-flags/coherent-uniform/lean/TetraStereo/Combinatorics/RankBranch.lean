import Mathlib.Data.Nat.Find

/-! Ordinary, eventually constant prefixes of the least surviving boxes.
No decision procedure for extension of a front is assumed. -/
namespace Graviterra.RankBranch

/-- w encodes a binary word padded on the left to a specified length. -/
def trim : ℕ → ℕ → ℕ
  | 0, w => w
  | n+1, w => trim n (w / 2)

lemma dropLast (n w : ℕ) : trim (n+1) w = trim n w / 2 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => exact ih (w / 2)

lemma monotoneTrim (n : ℕ) {a b : ℕ} (h : a ≤ b) : trim n a ≤ trim n b := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih (Nat.div_le_div_right h)

structure Search where
  ok : ℕ → ℕ → Prop
  test : ∀ n, DecidablePred (ok n)
  bound : ∀ {n w}, ok n w → w < 2^n
  parent : ∀ {n w}, ok (n+1) w → ok n (w/2)
  feasible : ∀ n, ∃ w, ok n w

namespace Search
variable (S : Search)
attribute [local instance] Search.test

def first (n : ℕ) := Nat.find (S.feasible n)
def front (k n : ℕ) := trim n (S.first (k+n))

theorem valid (k n : ℕ) : S.ok k (S.front k n) := by
  have aux : ∀ (d v : ℕ), S.ok (k+d) v → S.ok k (trim d v) := by
    intro d
    induction d with
    | zero => exact fun _ hv => hv
    | succ d ih => exact fun v hv => ih (v/2) (S.parent hv)
  exact aux n _ (Nat.find_spec (S.feasible (k+n)))

theorem step (k n : ℕ) : S.front k n ≤ S.front k (n+1) :=
  monotoneTrim n (Nat.find_min' (S.feasible (k+n))
    (S.parent (Nat.find_spec (S.feasible (k+n+1)))))

noncomputable section
open Classical

/-- Specification of the limiting front. It is approximated by front k n. -/
def branch (k : ℕ) :=
  Nat.findGreatest (fun w => ∃ n, S.front k n = w) (2^k)

theorem stabilizes (k : ℕ) : ∃ N, ∀ n ≥ N, S.front k n = S.branch k := by
  have att : ∃ N, S.front k N = S.branch k := by
    exact Nat.findGreatest_spec (P := fun w => ∃ n, S.front k n = w)
      (Nat.le_of_lt (S.bound (S.valid k 0))) ⟨0,rfl⟩
  obtain ⟨N,hN⟩ := att
  refine ⟨N, fun n h => Nat.le_antisymm ?_ ?_⟩
  · exact Nat.le_findGreatest (P := fun w => ∃ m, S.front k m = w)
      (Nat.le_of_lt (S.bound (S.valid k n))) ⟨n,rfl⟩
  · rw [← hN]
    induction n, h using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ m _ ih => exact Nat.le_trans ih (S.step k m)

theorem survives (k : ℕ) : S.ok k (S.branch k) := by
  obtain ⟨N,hN⟩ := S.stabilizes k
  rw [← hN N (Nat.le_refl _)]
  exact S.valid k N

theorem consistent (k : ℕ) : S.branch (k+1) / 2 = S.branch k := by
  obtain ⟨A,hA⟩ := S.stabilizes (k+1)
  obtain ⟨B,hB⟩ := S.stabilizes k
  rw [← hA (A+B) (by omega), ← hB (A+B+1) (by omega)]
  unfold front
  rw [dropLast, show k+1+(A+B) = k+(A+B+1) by omega]

/-- No surviving infinite word can be lexicographically smaller. -/
theorem least (f : ℕ → ℕ) (ok : ∀ k, S.ok k (f k))
    (compat : ∀ k, f (k+1) / 2 = f k) (k : ℕ) : S.branch k ≤ f k := by
  obtain ⟨N,hN⟩ := S.stabilizes k
  have shrink : trim N (f (k+N)) = f k := by
    clear hN
    induction N with
    | zero => rfl
    | succ n ih =>
      rw [trim, Nat.add_succ, compat]
      exact ih
  rw [← hN N (Nat.le_refl _)]
  exact Nat.le_trans (monotoneTrim N (Nat.find_min' (S.feasible (k+N)) (ok _))) (Nat.le_of_eq shrink)

end
end Search
#print axioms Search.stabilizes
#print axioms Search.survives
#print axioms Search.consistent
#print axioms Search.least
end Graviterra.RankBranch
