import TetraStereo.Combinatorics.PositiveSchedules

/-! # A local selector comparison on an arbitrary finite cube -/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {n : ℕ} (c : Fin n ↪ ι) (a b : ι)

def indicator (i : ι) : ℝ := if i = a ∨ i ∈ Set.range c then 1 else 0

def swapOn (x : Bits ι) (i : ι) : Bool :=
  if ∀ j, x (c j) = false then x (Equiv.swap a b i) else x i

variable (ha : ∀ i, c i ≠ a) (hb : ∀ i, c i ≠ b)

include ha hb in
theorem swapOn_controls (x : Bits ι) (j : Fin n) : swapOn c a b x (c j) = x (c j) := by
  simp [swapOn,Equiv.swap_apply_of_ne_of_ne (ha j) (hb j)]

include ha hb in
theorem swapOn_twice (x : Bits ι) : swapOn c a b (swapOn c a b x) = x := by
  funext i
  unfold swapOn
  by_cases t : ∀ j, x (c j) = false
  · have w : ∀ j, x (Equiv.swap a b (c j)) = false := by
      intro j
      rw [Equiv.swap_apply_of_ne_of_ne (ha j) (hb j)]
      exact t j
    simp [t,w]
  simp [t]

def swapIf (ha : ∀ i, c i ≠ a) (hb : ∀ i, c i ≠ b) : Equiv.Perm (Bits ι) :=
  ⟨swapOn c a b,swapOn c a b,swapOn_twice c a b ha hb,swapOn_twice c a b ha hb⟩

variable {S : Rules} (h : Output S)

def SelectorCost : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι ↪ ℕ)
    (c : Fin (2*k) ↪ ι) (a b : ι), a ≠ b → ∀ (ha : ∀ i, c i ≠ a) (hb : ∀ i, c i ≠ b)
    (pool : Bits (Fin (2*k)) ↪ ι), pool (fun _ => false) = b → (∀ i, pool i ≠ a) →
    (∀ i j, pool i ≠ c j) →
    sq (realized S) (schedule h u 1 (indicator c a))
      (schedule h u (swapIf c a b ha hb) (indicator c a)) ≤ 6/(2:ℝ)^k

#print axioms swapOn_twice
#print axioms SelectorCost
end
end Graviterra.FairBridge
