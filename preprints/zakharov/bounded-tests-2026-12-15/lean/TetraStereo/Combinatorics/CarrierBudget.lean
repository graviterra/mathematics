import TetraStereo.Combinatorics.MomentFive

/-!
# Pair-site accounting in the five-dimensional problem

Conditional on the local geometric counting estimates. A slot has n vertices,
D incidences with marked faces, e nonvertex sites on exactly two faces and H
unordered pairs of vertices whose midpoint is such a site. The midpoint can
belong to a different slot. Geometry enters in the hypotheses of `thirteen`.
-/
namespace Zakharov.CarrierBudget
open Finset

def WithSites (n D e : ℕ) : Prop :=
  (e = 1 ∧ n ≤ 3 ∧ (n = 2 → 4 ≤ D) ∧ (n = 3 → 7 ≤ D)) ∨
  (e = 2 ∧ n ≤ 2 ∧ (n = 1 → 2 ≤ D) ∧ (n = 2 → 5 ≤ D)) ∨
  (e = 3 ∧ n ≤ 1 ∧ (n = 1 → 3 ≤ D))

def Small (n D H : ℕ) : Prop :=
  (n ≤ 3 ∧ (n = 2 → 2 ≤ D) ∧ (n = 3 → 6 ≤ D)) ∨
  ((n = 4 ∨ n = 5) ∧ ∃ b : ℕ, b ≤ 3 ∧ 3*n ≤ D+b ∧
    (b = 3 → 3*n ≤ H+9) ∧ (n = 5 → b = 2 → 3 ≤ H) ∧
    (n = 5 → b = 1 → 2 ≤ H))

/-- m counts vertices of degree three and z counts vertices of degree ≥ 5. -/
def Large (n D H : ℕ) : Prop :=
  6 ≤ n ∧ ∃ m z : ℕ, 4*n+z ≤ D+m ∧ m ≤ 6 ∧
   (m = 5 → 3 ≤ H) ∧ (m = 6 → 6 ≤ H) ∧
   m*n ≤ 2*H+7*m ∧ (0 < m → n ≤ 13) ∧
   (m = 0 → n ≠ z → n ≤ 29 ∧ (n-z)*(n-17) ≤ 2*H)

def Slot (n D e H : ℕ) : Prop :=
  WithSites n D e ∨ (e = 0 ∧ (Small n D H ∨ Large n D H))

theorem estimate {n D e H : ℕ} (h : Slot n D e H) :
    58*n + 20*e ≤ 106 + 13*D + 5*H := by
  rcases h with h | ⟨rfl,h | h⟩
  · unfold WithSites at h
    omega
  · rcases h with h | ⟨hn,b,hb⟩ <;> omega
  obtain ⟨_,m,z,_,_,_,_,_,_,hg⟩ := h
  by_cases hm : m = 0
  · by_cases he : n = z
    · omega
    obtain ⟨_,ht⟩ := hg hm he
    by_cases hn : n ≤ 17
    · omega
    have : n-z ≤ 2*H :=
      le_trans (Nat.le_mul_of_pos_right _ (show 0 < n-17 by omega)) ht
    omega
  have : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem aggregate {s M : ℕ} (n D e H : Fin s → ℕ)
    (colors : s + M = 32)
    (incidences : ∑ i, D i ≤ 32*M)
    (support : ∑ i, H i ≤ 4 * ∑ i, e i)
    (slots : ∀ i, Slot (n i) (D i) (e i) (H i)) :
    58 * ∑ i, n i ≤ 3392 + 310*M := by
  have h := sum_le_sum (s := univ) (fun i _ => estimate (slots i))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  omega

theorem thirteen {s M : ℕ} (n D e H : Fin s → ℕ)
    (colors : s + M = 32) (vertices : 123 ≤ ∑ i, n i)
    (incidences : ∑ i, D i ≤ 32*M)
    (support : ∑ i, H i ≤ 4 * ∑ i, e i)
    (slots : ∀ i, Slot (n i) (D i) (e i) (H i)) :
    13 ≤ M := by
  have := aggregate n D e H colors incidences support slots
  omega

assert_kernel_only thirteen
#print axioms Zakharov.CarrierBudget.thirteen
end Zakharov.CarrierBudget
