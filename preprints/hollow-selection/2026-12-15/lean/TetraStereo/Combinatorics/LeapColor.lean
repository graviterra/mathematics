import TetraStereo.Combinatorics.LeapSelectionTernary

/-! # Every linear-size palette eventually admits a monochromatic mixed zero sum -/

namespace EmptySimplex.Leap

open Finset EmptySimplex.Contraction EmptySimplexPacking
open scoped Classical

namespace Growth

private theorem lower (b t : ℕ) :
    (b + t) * b^t ≤ b * (b+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ ≤ ((b+t) * b^t) * (b+1) := by
        rw [pow_succ]
        calc
          _ ≤ (b + (t+1)) * b ^ t * b + t * b ^ t := by
            rw [← mul_assoc]
            exact Nat.le_add_right _ _
          _ = _ := by ring
      _ ≤ _ := by rw [pow_succ,← mul_assoc b]; exact Nat.mul_le_mul_right _ ih

private theorem square (t : ℕ) (h : 4 ≤ t) : t^2 ≤ 2^t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ]
    have haux := Nat.mul_le_mul_right t (show 3 ≤ t by omega)
    have haux' : (t+1)^2 ≤ t^2 * 2 := by
      rw [show (t+1)^2 = t^2 + (2*t+1) from by ring]
      rw [pow_two] at *
      omega
    exact haux'.trans (Nat.mul_le_mul_right _ ih)

theorem overtake (A b q : ℕ) (hb : 0 < b) (h : b < q) :
    ∃ l : ℕ, A * (3*l+1) * (4*b^l) < q^l := by
  have h₀ : 2 * b^b ≤ (b+1)^b := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [← mul_assoc, Nat.mul_two]
    exact lower b b
  let t := A * (3*b+1) * 4 + 4
  have ht : 4 ≤ t := by unfold t; omega
  have h₁ : A * (3*(b*t)+1) * 4 < 2^t := by
    calc
      _ ≤ A * (3*(b*t)+t) * 4 :=
        Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left A (by omega))
      _ = (A * (3*b+1) * 4) * t := by ring
      _ < t^2 := by
        rw [pow_two]
        exact Nat.mul_lt_mul_of_pos_right (by unfold t; omega) (by omega)
      _ ≤ _ := square t ht
  refine ⟨b*t,?_⟩
  calc
    _ = (A * (3*(b*t)+1) * 4) * b^(b*t) := by ring
    _ < 2^t * b^(b*t) := Nat.mul_lt_mul_of_pos_right h₁ (Nat.pow_pos hb)
    _ = (2 * b^b)^t := by rw [pow_mul,mul_pow]
    _ ≤ ((b+1)^b)^t := Nat.pow_le_pow_left h₀ _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_left h _

def base (p : ℕ) := if p = 3 then 343 else 1024

variable {p : ℕ} [Fact p.Prime]

theorem gap (hp : 2 < p) : base p < p^3 * 16 := by
  by_cases h : p = 3
  · subst p; decide
  have hn : p ≠ 4 := by
    intro he
    have hf : Nat.Prime p := Fact.out
    rw [he] at hf
    exact (by decide : ¬ Nat.Prime 4) hf
  have hp' : 5 ≤ p := by omega
  rw [base,if_neg h]
  exact lt_of_lt_of_le (by decide : 1024 < 5^3 * 16)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp' _))

theorem fiber {l : ℕ} {ι : Type} [Fintype ι] {v : ι → Space p (3*l)}
    (hv : Hollow p v) : Fintype.card ι * 16^l ≤ 4 * (base p)^l := by
  by_cases h : p = 3
  · subst p; exact Ternary.ternary_bound hv
  calc
    _ ≤ 4^(3*l) * 16^l := Nat.mul_le_mul_right _ (weak_bound hv)
    _ = (base p)^l := by rw [base,if_neg h,pow_mul,← mul_pow]; rfl
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

end Growth

theorem color_bound (p A : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ k : ℕ, ∀ (K : Type) [Fintype K], Fintype.card K ≤ A * (k + 1) →
      ∀ g : Space p k → K, ∃ a : Fin p → Space p k,
        (∑ i, a i) = 0 ∧ ¬ (∀ i j, a i = a j) ∧ (∀ i j, g (a i) = g (a j)) := by
  have hpos : 0 < Growth.base p := by unfold Growth.base; split <;> decide
  obtain ⟨l,hl⟩ := Growth.overtake A _ _ hpos (Growth.gap hp)
  refine ⟨3*l,?_⟩
  intro K _ hK g
  by_contra hn
  let S (b : K) := univ.filter fun x ↦ g x = b
  have bound (b : K) : (S b).card * 16^l ≤ 4 * Growth.base p ^ l := by
    have hh : Hollow p (fun x : ↥(S b) ↦ x.val) := by
      intro a ha
      have he (i : Fin p) : g (a i).val = b := (mem_filter.mp (a i).property).2
      by_contra h
      exact hn ⟨fun i ↦ (a i).val,ha,fun hc ↦ h fun i j ↦ Subtype.ext (hc i j),
        fun i j ↦ (he i).trans (he j).symm⟩
    rw [← Fintype.card_coe]
    exact Growth.fiber hh
  have hc : Fintype.card (Space p (3*l)) = ∑ b : K, (S b).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := g) fun x _ ↦ mem_univ (g x)
  apply hl.not_ge
  calc
    (p^3*16)^l = Fintype.card (Space p (3*l)) * 16^l := by
      rw [mul_pow,← pow_mul]
      simp only [Space,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    _ = ∑ b : K, (S b).card * 16^l := by rw [hc,sum_mul]
    _ ≤ ∑ _b : K, 4 * Growth.base p ^ l := sum_le_sum fun b _ ↦ bound b
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hK

assert_kernel_only Growth.overtake
assert_kernel_only Growth.fiber
assert_kernel_only color_bound

end EmptySimplex.Leap
