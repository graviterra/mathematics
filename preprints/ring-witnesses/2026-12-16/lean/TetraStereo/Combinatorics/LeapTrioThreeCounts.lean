import TetraStereo.Combinatorics.UniversalRecoverPooled

/-! # A sharp concentration threshold for forty-one sites in classes of size ten

A nonempty, nonfull class costs at least nine units of the deficit
10 ∑ cᵢ − ∑ cᵢ². If at most three classes are full, the largest possible
moment is 385, attained by counts 10,10,10,9,2,0,0.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio

open Finset

private def full (t : ℕ) : ℕ := if t = 10 then 1 else 0
private def interior (t : ℕ) : ℕ := if 0 < t ∧ t < 10 then 1 else 0
private def single (t : ℕ) : ℕ := if t = 1 then 1 else 0

private theorem charge (t : ℕ) (ht : t ≤ 10) :
    t^2 + 9*interior t ≤ 10*t ∧
    t + 8*single t ≤ 9*interior t + 10*full t ∧
    t^2 + 18*interior t + 10*full t ≤ 11*t + 8*single t := by
  have table : ∀ a : Fin 11,
      a.val^2 + 9*interior a.val ≤ 10*a.val ∧
      a.val + 8*single a.val ≤ 9*interior a.val + 10*full a.val ∧
      a.val^2 + 18*interior a.val + 10*full a.val ≤ 11*a.val + 8*single a.val := by
    decide
  exact table ⟨t,by omega⟩

theorem full_classes (c : Fin 7 → ℕ) (cap : ∀ j, c j ≤ 10)
    (mass : ∑ j, c j = 41) (high : 386 ≤ ∑ j, (c j)^2) :
    (univ.filter fun j => c j = 10).card = 4 := by
  have a := sum_le_sum (s := univ) (fun j _ => (charge _ (cap j)).1)
  have b := sum_le_sum (s := univ) (fun j _ => (charge _ (cap j)).2.1)
  have d := sum_le_sum (s := univ) (fun j _ => (charge _ (cap j)).2.2)
  have e : ∑ j, 10*full (c j) ≤ ∑ j, c j := by
    apply sum_le_sum
    intro j _
    unfold full
    split <;> omega
  simp only [sum_add_distrib,← mul_sum,mass] at a b d e
  rw [card_filter]
  change (∑ j, full (c j)) = 4
  have few : (∑ j, interior (c j)) ≤ 2 := by omega
  have ge : 3 ≤ ∑ j, full (c j) := by omega
  by_cases eq : (∑ j, full (c j)) = 3
  · have two : (∑ j, interior (c j)) = 2 := by omega
    have none : (∑ j, single (c j)) = 0 := by omega
    omega
  omega

/-- In five classes of size at least eight there is just one extra site. -/
theorem fifth_moment (c : Fin 5 → ℕ) (base : ∀ i, 8 ≤ c i)
    (mass : ∑ i, c i = 41) : ∑ i, (c i)^2 = 337 := by
  have bound (i : Fin 5) : c i ≤ 9 := by
    have a := add_sum_erase univ c (mem_univ i)
    have b : ∑ _j ∈ univ.erase i, 8 ≤ ∑ j ∈ univ.erase i, c j :=
      sum_le_sum fun j _ => base j
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul] at b
    omega
  have lin (i : Fin 5) : (c i)^2 + 72 = 17*c i := by
    rcases (show c i = 8 ∨ c i = 9 by have := base i;have := bound i;omega) with h|h <;>
      rw [h] <;> decide
  have sum := sum_congr (s₁ := univ) rfl (fun i _ => lin i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum,mass] at sum
  omega

assert_kernel_only full_classes
assert_kernel_only fifth_moment

end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
