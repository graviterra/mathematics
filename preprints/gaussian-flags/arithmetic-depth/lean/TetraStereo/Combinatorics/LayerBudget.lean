import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Layer transport in the finite weighted score law, and the final scalar
bound from the integrated shift and Gaussian estimates of LAYER.md. -/

namespace Graviterra.LayerBudget
noncomputable section

/-- The integrated high mark of a point on a sum window is confined to
the smaller of two thresholds. -/
theorem cutoff (x y h d : ℝ) :
    (h ≤ x+y ∧ y ≥ (h+d)/2) ↔ h ≤ min (x+y) (2*y-d) := by
  rw [le_min_iff]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨u,by linarith⟩
  · rintro ⟨u,v⟩
    exact ⟨u,by linarith⟩

/-- The displaced cutoff moves at most twice as far as the outside score. -/
theorem cost (x y z d : ℝ) :
    min (x+z) (2*z-d) - min (x+y) (2*y-d) ≤ 2*|z-y| := by
  have p := le_abs_self (z-y)
  have n := abs_nonneg (z-y)
  rcases le_total (x+y) (2*y-d) with h|h
  · rw [min_eq_left h]
    linarith [min_le_left (x+z) (2*z-d)]
  · rw [min_eq_right h]
    linarith [min_le_right (x+z) (2*z-d)]

variable {ι : Type*} [Fintype ι]

def mass (A F : ι → ℝ) := ∑ x, F x * A x

def surplus (A C : ι → ℝ) := ∑ x, max (A x - C x) 0

/-- Every prefix has its imbalance bounded by the same positive part. -/
theorem prefix_le (A C F : ι → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (he : ∑ x, A x = ∑ x, C x) :
    mass C F ≤ mass A F + surplus A C := by
  have point (x : ι) : F x * C x - F x * A x + (A x - C x) ≤ max (A x - C x) 0 := by
    rcases hF x with ⟨p,q⟩
    rcases le_total 0 (A x - C x) with h|h
    · rw [max_eq_left h]
      linarith [mul_nonneg p h]
    · rw [max_eq_right h]
      linarith [mul_nonneg (sub_nonneg.mpr q) (neg_nonneg.mpr h)]
  have r := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    he, sub_self, add_zero] at r
  unfold mass surplus
  linarith

/-- L = n+1 layers. The bottom has no earlier mass available to it. -/
theorem budget (A C : ι → ℝ) (F : ℕ → ι → ℝ) (n : ℕ) (error : ℝ)
    (hF : ∀ i x, 0 ≤ F i x ∧ F i x ≤ 1)
    (he : ∑ x, A x = ∑ x, C x)
    (h0 : ∀ x, F 0 x = 0) (hL : ∀ x, F (n+1) x = 1)
    (hs : ∀ i ≤ n, mass A (F (i+1)) ≤ mass C (F i) + error) :
    ∑ x, A x ≤ n * surplus A C + (n+1 : ℝ) * error := by
  have bound (i : ℕ) (hi : i ≤ n) :
      mass A (F (i+1)) ≤ (i:ℝ) * surplus A C + (i+1 : ℝ) * error := by
    induction i with
    | zero =>
      have z := hs 0 (Nat.zero_le n)
      have e : mass C (F 0) = 0 := by simp [mass,h0]
      simpa only [e, zero_add, Nat.cast_zero, zero_mul, one_mul] using z
    | succ i ih =>
      have s := hs (i+1) hi
      have p := prefix_le A C (F (i+1)) (hF (i+1)) he
      have q := ih (by omega)
      rw [Nat.cast_succ]
      linarith
  have h := bound n le_rfl
  simpa [mass,hL] using h

/-- Given the integrated shift (with d the fourth root of the defect)
and the two Gaussian bounds with P = π, the depth obstruction follows. -/
theorem rate (A C : ι → ℝ) (F : ℕ → ι → ℝ) (n : ℕ)
    (P d ε : ℝ) (hp : 0 < P) (hd : 0 ≤ d) (heps : 0 ≤ ε)
    (hF : ∀ i x, 0 ≤ F i x ∧ F i x ≤ 1)
    (he : ∑ x, A x = ∑ x, C x)
    (h0 : ∀ x, F 0 x = 0) (hL : ∀ x, F (n+1) x = 1)
    (hs : ∀ i ≤ n, mass A (F (i+1)) ≤ mass C (F i) +
      Real.exp ((n+1 : ℝ)^2/P) * (12*d + 4*ε))
    (hb : (n+1 : ℝ) * (1/P) ≤ (∑ x, A x) +
      Real.exp ((n+1 : ℝ)^2/P) * (5*ε + d))
    (hu : surplus A C ≤ 1/P + Real.exp ((n+1 : ℝ)^2/P) * (12*ε + d)) :
    Real.exp (-((n+1 : ℝ)^2/P)) / (16*P*(n+1 : ℝ)) ≤ d+ε := by
  let M := Real.exp ((n+1 : ℝ)^2/P)
  have hm : 0 < M := Real.exp_pos _
  have b := budget A C F n _ hF he h0 hL hs
  have u := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)
  have rem : 0 ≤ M * (3*(n+1 : ℝ)*d + 7*ε) := by positivity
  have v : 1/P ≤ (d+ε)*(M*(16*(n+1 : ℝ))) := by
    unfold M at rem ⊢
    linarith only [rem,b,u,hb]
  rw [Real.exp_neg, inv_eq_one_div, div_div, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hp] at v
  unfold M at v
  linarith only [v]

#print axioms cost
#print axioms budget
#print axioms rate
end
end Graviterra.LayerBudget
