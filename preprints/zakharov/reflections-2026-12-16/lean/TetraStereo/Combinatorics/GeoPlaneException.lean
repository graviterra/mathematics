import TetraStereo.Combinatorics.GeoPlaneBands
import TetraStereo.Combinatorics.GeoPlaneSmallTwo

/-!
# Splitting a deficient 5–8–5 side

In dimension four, a rank-two bounded image with these three level
counts admits a binary row. Under the dimension-three cap it has two
layers of size nine. Both meet at least two original levels.
-/
namespace Zakharov.Family
open Finset
open scoped Classical
variable {n d : ℕ} {g : Family d n} {x : Fin n → ℤ}

theorem binary_row {r : Row (Fin n)} (hr : g.Global r) {i j : Fin n} (ne : r i ≠ r j)
    (cover : ∀ k, r k = r i ∨ r k = r j) :
    ∃ z : Row (Fin n), g.Global z ∧ (∀ k, z k = 0 ∨ z k = 1) ∧ z i = 0 ∧ z j = 1 := by
  let z := fun k => if r k = r i then (0:ℤ) else 1
  refine ⟨z,?_,fun k => by by_cases h : r k = r i <;> simp [z,h],by simp [z],by simp [z,ne.symm]⟩
  apply saturated (sub_ne_zero.mpr ne.symm)
  have h : (fun k => (r j - r i) * z k) = fun k => 1 * r k + -1 * r i := by
    funext k
    rcases cover k with hk|hk
    · simp [z,hk]
    · simp [z,hk,ne.symm,sub_eq_add_neg]
  rw [h]
  exact linear hr (g.const_global (r i)) 1 (-1)

theorem Base.exception {g : Family 4 n} (R : Base g 2)
    (hx : g.Global x) (range : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (h0 : #(univ.filter fun i => x i = 0) = 5)
    (h1 : #(univ.filter fun i => x i = 1) = 8)
    (h2 : #(univ.filter fun i => x i = 2) = 5)
    (cap : L 3 ≤ 9) :
    ∃ z : Row (Fin n), g.Global z ∧ (∀ k, z k = 0 ∨ z k = 1) ∧
      ∀ t : ℤ, t = 0 ∨ t = 1 → #(univ.filter fun i => z i = t) = 9 ∧
        ∃ i j, z i = t ∧ z j = t ∧ x i ≠ x j := by
  have mass (t : ℤ) (ht : 0 ≤ t) (ht' : t ≤ 2) :
      L 2 < #(univ.filter fun i => x i = t) ∧ #(univ.filter fun i => x i = t) ≤ 8 := by
    rw [L_two]
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl <;> omega
  obtain ⟨r,hr,i,j,ne,cover⟩ := R.bands_of_mass (e:=2) stable_two hx range
    (fun t a b => (mass t a b).1)
  obtain ⟨z,hz,hb,hi,hj⟩ := binary_row hr ne cover
  have N : n = 18 := by
    have eq (k) : (1:ℕ) = (if x k = 0 then 1 else 0) +
        (if x k = 1 then 1 else 0) + (if x k = 2 then 1 else 0) := by
      have := range k
      split_ifs <;> omega
    have h := sum_congr (s₁:=univ) rfl (fun k _ => eq k)
    simpa [sum_add_distrib,sum_boole,h0,h1,h2] using h
  have small (t : ℤ) : #(univ.filter fun i => z i = t) ≤ 9 :=
    (recurs_le stable_three (g.level_recurs hz (show z i ≠ z j by omega) _ t
      (fun k hk => (mem_filter.mp hk).2))).trans cap
  have split : #(univ.filter fun i => z i = 0) + #(univ.filter fun i => z i = 1) = 18 := by
    have eq (k) : (if z k = 0 then 1 else 0) + (if z k = 1 then 1 else 0) = (1:ℕ) := by
      rcases hb k with h|h <;> simp [h]
    have h := sum_congr (s₁:=univ) rfl (fun k _ => eq k)
    simpa [sum_add_distrib,sum_boole,N] using h
  refine ⟨z,hz,hb,fun t ht => ?_⟩
  have size : #(univ.filter fun i => z i = t) = 9 := by
    have := small 0
    have := small 1
    rcases ht with rfl|rfl <;> omega
  refine ⟨size,?_⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(univ.filter fun i => z i = t) by omega)
  by_contra! h
  have sub : (univ.filter fun i => z i = t) ⊆ (univ.filter fun i => x i = x a) :=
    fun k hk => mem_filter.mpr ⟨mem_univ _,h k a (mem_filter.mp hk).2 (mem_filter.mp ha).2⟩
  have := (card_le_card sub).trans (mass (x a) (range a).1 (range a).2).2
  omega

assert_kernel_only binary_row
assert_kernel_only Base.exception
end Zakharov.Family
