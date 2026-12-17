import TetraStereo.Combinatorics.PhaseLimit
import Mathlib.Tactic.LinearCombination

/-!
# A single complement for a family with d bounded coordinates in dimension d+1

Work in coefficient space. The d coordinate functionals are independent.
Choose one vector outside their span and use injectivity on a finite space.
This even works when the original finite-field configuration has redundant
coordinates.
-/

namespace Zakharov.Family
open Filter Finset
open scoped Classical
variable {d n : ℕ}

private theorem complete {K : Type} [Field K] [Fintype K]
    (w : Fin d → Fin (d+1) → K)
    (hi : ∀ a : Fin d → K, (∀ l, ∑ k, a k * w k l = 0) → ∀ k, a k = 0) :
    ∃ y : Fin (d+1) → K, ∀ v : Fin (d+1) → K, ∃ t : K, ∃ a : Fin d → K,
      ∀ l, v l = t * y l + ∑ k, a k * w k l := by
  let T (a : Fin d → K) (l : Fin (d+1)) := ∑ k, a k * w k l
  have gap : ¬ Function.Surjective T := by
    intro surj
    have he := Fintype.card_le_of_surjective T surj
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at he
    exact (pow_lt_pow_right₀ (Fintype.one_lt_card (α := K)) (Nat.lt_succ_self d)).not_ge he
  unfold Function.Surjective at gap
  push_neg at gap
  obtain ⟨y,hy⟩ := gap
  let f (a : Fin (d+1) → K) (l : Fin (d+1)) := a 0 * y l + T (fun k => a k.succ) l
  have inj : Function.Injective f := by
    intro a b h
    have eq (l : Fin (d+1)) : (b 0-a 0)*y l = ∑ k, (a k.succ-b k.succ) * w k l := by
      simp only [sub_mul, sum_sub_distrib]
      have hh := congrFun h l
      unfold f T at hh
      linear_combination -hh
    have h0 : b 0-a 0 = 0 := by
      by_contra hn
      apply hy (fun k => (b 0-a 0)⁻¹*(a k.succ-b k.succ))
      funext l
      simp only [T, mul_assoc, ← mul_sum, ← eq l, inv_mul_cancel_left₀ hn]
    have hr := hi (fun k => a k.succ-b k.succ) (fun l => by rw [← eq l,h0,zero_mul])
    funext i
    refine Fin.cases (sub_eq_zero.mp h0).symm ?_ i
    exact fun j => sub_eq_zero.mp (hr j)
  refine ⟨y,fun v => ?_⟩
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj v
  exact ⟨a 0,fun k => a k.succ,fun l => (congrFun ha l).symm⟩

private theorem field_completion {K : Type} [Field K] [Fintype K]
    (X : Fin n → Fin (d+1) → K) (b : Fin d → Fin n → K)
    (h : ∀ k, ∃ c : K, ∃ a : Fin (d+1) → K, ∀ i, b k i = c + ∑ j, a j * X i j)
    (hi : ∀ c : K, ∀ a : Fin d → K,
      (∀ i, c + ∑ k, a k * b k i = 0) → c = 0 ∧ ∀ k, a k = 0) :
    ∃ y : Fin n → K, ∀ r : Fin n → K,
      (∃ c : K, ∃ a : Fin (d+1) → K, ∀ i, r i = c + ∑ k, a k * X i k) →
      ∃ t c : K, ∃ a : Fin d → K, ∀ i, r i = t*y i + (c + ∑ k, a k * b k i) := by
  choose C w hw using h
  have decomp (a : Fin d → K) (i : Fin n) : ∑ k, a k * b k i =
      (∑ k, a k * C k) + ∑ l, (∑ k, a k * w k l) * X i l := by
    simp only [hw, mul_add, mul_sum, Finset.sum_mul, mul_assoc, sum_add_distrib]
    rw [sum_comm (s := univ) (t := univ) (f := fun k l => a k * (w k l * X i l))]
  have ind (a : Fin d → K) (ha : ∀ l, ∑ k, a k * w k l = 0) : ∀ k, a k = 0 := by
    apply (hi (-(∑ k, a k * C k)) a ?_).2
    intro i
    simp [decomp,ha]
  obtain ⟨v,hv⟩ := complete w ind
  refine ⟨fun i => ∑ l, v l * X i l,?_⟩
  rintro r ⟨c,u,hu⟩
  obtain ⟨t,a,ha⟩ := hv u
  refine ⟨t,c-∑ k, a k*C k,a,fun i => ?_⟩
  simp only [hu, ha, decomp, add_mul, mul_assoc, sum_add_distrib, mul_sum]
  ring

theorem complement (f : Family (d+1) n) (b : Fin d → Fin n → ℤ)
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin d → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0) :
    ∀ᶠ j in (u : Filter ℕ), ∃ y : Fin n → ZMod (f.p j), ∀ r : Fin n → ZMod (f.p j),
      (∃ c : ZMod (f.p j), ∃ a : Fin (d+1) → ZMod (f.p j), ∀ i, r i = c + ∑ k, a k * f.X j i k) →
      ∃ t c : ZMod (f.p j), ∃ a : Fin d → ZMod (f.p j),
        ∀ i, r i = t * y i + (c + ∑ k, a k * (b k i : ZMod (f.p j))) := by
  have h' := eventually_all.mpr (fun k => (f.affine _ _).mp (h k))
  refine (h'.and hi).mono fun j hj => ?_
  letI : Fact (f.p j).Prime := ⟨f.prime j⟩
  apply field_completion (f.X j) (fun k i => (b k i : ZMod (f.p j))) _ hj.2
  intro k
  obtain ⟨c,a,ha⟩ := hj.1 k
  exact ⟨c,a,fun i => ha i trivial⟩

assert_kernel_only complement
end Zakharov.Family
