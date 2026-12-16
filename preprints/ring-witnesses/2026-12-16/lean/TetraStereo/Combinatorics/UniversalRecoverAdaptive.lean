import TetraStereo.Combinatorics.UniversalRecoverAdaptiveBase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Adaptive lower bound from single-residue alternatives

The first replies follow x. Each such reply rules against just one alternative
among the q single-residue flips. Before q*(f+1) replies some alternative
has incurred at most f lies. Follow that alternative for at most e replies
and then erase at most s replies. Both words fit the very same history,
including every decision by the strategy.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Finset

variable {P : Strategy} {p q m e f s : ℕ} {x : ℕ → Bool}

private theorem honest (P : Strategy) (x : ℕ → Bool) (hq : 0 < q) (k : ℕ) :
    ∃ t : List (Option Bool), t.length = k ∧ lies P x t = 0 ∧ missing t = 0 ∧
      ∑ a ∈ range q, lies P (flipResidue q a x) t = k := by
  induction k with
  | zero => exact ⟨[],by simp [lies,missing]⟩
  | succ k ih =>
    obtain ⟨t,len,c,b,total⟩ := ih
    refine ⟨some (x (P t)) :: t,by simp [len],?_,by simp [missing,b],?_⟩
    · cases hx : x (P t) <;> simp [lies,hx,c]
    have single (a : ℕ) (ha : a ∈ range q) :
        (if some (x (P t)) = some (!(flipResidue q a x (P t))) then 1 else 0 : ℕ) =
        (if P t % q = a then 1 else 0) := by
      by_cases g : P t % q = a <;> cases hx : x (P t) <;>
        simp [flipResidue,Nat.mod_eq_of_lt (mem_range.mp ha),g,hx]
    simp only [lies,sum_add_distrib,total]
    rw [sum_congr rfl single,sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt _ hq))]

private theorem follow (P : Strategy) (x y : ℕ → Bool) (t : List (Option Bool)) (k : ℕ) :
    ∃ u : List (Option Bool), u.length = t.length + k ∧ lies P x u ≤ lies P x t + k ∧
      lies P y u = lies P y t ∧ missing u = missing t := by
  induction k with
  | zero => exact ⟨t,by simp⟩
  | succ k ih =>
    obtain ⟨u,len,h,c,b⟩ := ih
    refine ⟨some (y (P u)) :: u,by simp [len,Nat.add_assoc],?_,?_,by simp [missing,b]⟩
    · rw [lies]
      split <;> omega
    cases hy : y (P u) <;> simp [lies,hy,c]

private theorem erase (P : Strategy) (x y : ℕ → Bool) (t : List (Option Bool)) (k : ℕ) :
    ∃ u : List (Option Bool), u.length = t.length + k ∧ lies P x u = lies P x t ∧
      lies P y u = lies P y t ∧ missing u = missing t + k := by
  induction k with
  | zero => exact ⟨t,by simp⟩
  | succ k ih =>
    obtain ⟨u,len,h,c,b⟩ := ih
    exact ⟨none :: u,by simp [lies,missing,h,c,b,len,Nat.add_assoc]⟩

/-- Asymmetric budgets. No periodicity of x is needed for the adversary. -/
theorem adaptive_overlap (P : Strategy) (x : ℕ → Bool) (hq : 0 < q)
    (short : m < q*(f+1)+e+s) :
    ∃ (a : ℕ) (t : List (Option Bool)), a < q ∧ t.length = m ∧
      Fits P e s x t ∧ Fits P f s (flipResidue q a x) t := by
  let k := min m (q*(f+1)-1)
  have pos : 0 < q*(f+1) := Nat.mul_pos hq (Nat.succ_pos _)
  obtain ⟨t,len,ok,clear,total⟩ := honest P x hq k
  obtain ⟨a,ha,low⟩ : ∃ a ∈ range q, lies P (flipResidue q a x) t ≤ f := by
    by_contra! h
    have le : q*(f+1) ≤ k := calc
      q*(f+1) = ∑ _ ∈ range q, (f+1) := by simp
      _ ≤ ∑ a ∈ range q, lies P (flipResidue q a x) t := sum_le_sum h
      _ = k := total
    unfold k at le
    omega
  let j := min e (m-k)
  obtain ⟨u,lu,ax,ay,au⟩ := follow P x (flipResidue q a x) t j
  obtain ⟨v,lv,bx,by',bv⟩ := erase P x (flipResidue q a x) u (m-k-j)
  refine ⟨a,v,mem_range.mp ha,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    unfold j k at * <;> omega

theorem lower (hp : 2 ≤ p) (pq : p ∣ q) (lt : p < q) (h : Identifies P e s m p q) :
    q*(e+1)+e+s ≤ m := by
  by_contra! short
  obtain ⟨a,t,_,len,fx,fy⟩ := adaptive_overlap P (pulse p) (by omega : 0 < q) short
  exact h t _ _ len (primitive_pulse hp) (flip_primitive (word_pulse hp) pq lt a) fx fy

assert_kernel_only adaptive_overlap
assert_kernel_only lower
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
