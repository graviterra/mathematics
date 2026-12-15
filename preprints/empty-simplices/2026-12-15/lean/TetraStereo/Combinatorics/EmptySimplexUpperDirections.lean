import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import TetraStereo.Combinatorics.EmptySimplexUpperMoments

/-!
# Orthogonal projections indexed by the projective line
The entry 'none' represents the direction (0,1) and 'some t' the direction (1,t).
-/
namespace EmptySimplexUpper
open Finset
variable {p n : ℕ} [Fact p.Prime]

abbrev Point (p : ℕ) := ZMod p × ZMod p
abbrev Dir (p : ℕ) := Option (ZMod p)

def read (r b : Point p) := r.1 * b.1 + r.2 * b.2

def project (d : Dir p) (r : Point p) : ZMod p :=
  match d with
  | none => r.2
  | some t => r.1 + t * r.2

def direction (b : Point p) : Dir p :=
  if b.1 = 0 then none else some (b.2/b.1)

def factor (b : Point p) : ZMod p :=
  if b.1 = 0 then b.2 else b.1

def bundle (G : Fin n → Point p) (d : Dir p) :=
  univ.filter fun i ↦ direction (G i) = d

omit [Fact p.Prime] in
theorem factor_ne {b : Point p} (h : b ≠ 0) : factor b ≠ 0 := by
  unfold factor
  split
  next h1 => exact fun h2 ↦ h (Prod.ext h1 h2)
  next h1 => exact h1

theorem read_factor (r b : Point p) : read r b = factor b * project (direction b) r := by
  by_cases h : b.1 = 0
  · simp [read, direction, project, factor, h, mul_comm]
  · simp only [read, direction, factor, if_neg h, project]
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h, mul_comm b.1, mul_comm b.2]

theorem exists_killed (r : Point p) : ∃ d : Dir p, project d r = 0 := by
  by_cases h : r.2 = 0
  · exact ⟨none,h⟩
  · exact ⟨some (-r.1/r.2), by simp [project, div_mul_cancel₀ _ h]⟩

theorem has_annihilator (d : Dir p) : ∃ r : Point p, r ≠ 0 ∧ project d r = 0 := by
  cases d with
  | none => exact ⟨(1,0), by simp, rfl⟩
  | some t => exact ⟨(-t,1), by simp, by simp [project]⟩

theorem project_pair {d e : Dir p} (h : d ≠ e) :
    Function.Bijective (fun r : Point p ↦ (project d r, project e r)) := by
  apply Finite.injective_iff_bijective.mp
  intro r s he
  have h₁ : project d r = project d s := congrArg Prod.fst he
  have h₂ : project e r = project e s := congrArg Prod.snd he
  cases d with
  | none =>
    cases e with
    | none => exact (h rfl).elim
    | some t =>
      change r.2 = s.2 at h₁
      simp only [project, h₁] at h₂
      exact Prod.ext (add_right_cancel h₂) h₁
  | some u =>
    cases e with
    | none =>
      change r.2 = s.2 at h₂
      simp only [project, h₂] at h₁
      exact Prod.ext (add_right_cancel h₁) h₂
    | some t =>
      have hu : u - t ≠ 0 := sub_ne_zero.mpr fun eq ↦ h (congrArg some eq)
      simp only [project] at h₁ h₂
      have h₃ : r.2 = s.2 := by
        apply mul_left_cancel₀ hu
        calc
          _ = (r.1 + u*r.2) - (r.1 + t*r.2) := by ring
          _ = _ := by rw [h₁, h₂]; ring
      rw [h₃] at h₁
      exact Prod.ext (add_right_cancel h₁) h₃

theorem pull_pair {d e : Dir p} (h : d ≠ e) (f g : ZMod p → ℤ) :
    (∑ r : Point p, f (project d r) * g (project e r)) =
      (∑ x, f x) * ∑ x, g x := by
  let eq := Equiv.ofBijective _ (project_pair h)
  calc
    _ = ∑ z : Point p, f z.1 * g z.2 := Fintype.sum_equiv eq _ _ (fun _ ↦ rfl)
    _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

theorem pull_one (d : Dir p) (f : ZMod p → ℤ) :
    (∑ r : Point p, f (project d r)) = (p : ℤ) * ∑ x, f x := by
  obtain ⟨e, he⟩ : ∃ e : Dir p, d ≠ e := by
    cases d with
    | none => exact ⟨some 0, by simp⟩
    | some _ => exact ⟨none, by simp⟩
  simpa [ZMod.card, mul_comm] using pull_pair he f (fun _ ↦ 1)

theorem direction_count (G : Fin n → Point p) :
    (∑ d : Dir p, ((bundle G d).card : ℤ)) = n := by
  have h := sum_fiberwise (univ : Finset (Fin n)) (fun i ↦ direction (G i)) (fun _ ↦ (1 : ℤ))
  simpa [bundle] using h

def balance (G : Fin n → Point p) (r : Point p) : ℤ := ∑ i, swing (read r (G i))

theorem byDirection (G : Fin n → Point p) (r : Point p) :
    balance G r =
      ∑ d : Dir p, groupSwing (bundle G d) (fun i ↦ factor (G i)) (project d r) := by
  unfold balance
  rw [← sum_fiberwise univ (fun i ↦ direction (G i)) (fun i ↦ swing (read r (G i)))]
  apply sum_congr rfl
  intro d _
  unfold groupSwing bundle
  apply sum_congr rfl
  intro i hi
  rw [read_factor, (mem_filter.mp hi).2]

theorem orthogonal (t : Dir p → ZMod p → ℤ) (hz : ∀ d, (∑ x, t d x) = 0) :
    (∑ r : Point p, (∑ d, t d (project d r))^2) =
      ∑ d, (p : ℤ) * ∑ x, t d x ^ 2 := by
  simp_rw [pow_two, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [sum_eq_single d]
  · rw [← mul_sum]
    exact pull_one d fun x ↦ t d x * t d x
  · intro e _ he
    rw [pull_pair (Ne.symm he) (t d) (t e), hz, zero_mul]
  · simp

theorem balance_lower (G : Fin n → Point p) (hg : ∀ i, G i ≠ 0) :
    (∑ d, oddWeight (bundle G d).card) * ((p : ℤ)^2*(p-1)*(p-2)) ≤
      3 * ∑ r, balance G r ^ 2 := by
  let t d := groupSwing (bundle G d) (fun i ↦ factor (G i))
  have ht d : (∑ x, t d x) = 0 := group_mean _ _ (fun i _ ↦ factor_ne (hg i))
  simp_rw [byDirection]
  rw [orthogonal t ht, sum_mul, mul_sum]
  apply sum_le_sum
  intro d _
  have h := group_energy (bundle G d) (fun i ↦ factor (G i)) (fun i _ ↦ factor_ne (hg i))
  calc
    _ = (p : ℤ) * (oddWeight (bundle G d).card * (p*(p-1)*(p-2))) := by ring
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)
      unfold t
      linarith

assert_kernel_only balance_lower
end EmptySimplexUpper
