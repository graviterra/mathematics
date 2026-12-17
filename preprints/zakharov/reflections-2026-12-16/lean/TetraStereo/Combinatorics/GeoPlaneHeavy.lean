import TetraStereo.Combinatorics.GeoPlaneWeights

/-!
# Three heavy levels whenever the midpoint is not saturated

Only the three midpoint caps are needed. If any midpoint has weight
below nine, the two adjacent corners carry at least five each. Every
midpoint has weight at least five, regardless of corner populations.
-/
namespace Zakharov.Family
open Finset Plane
open scoped Classical
variable {e n : ℕ} {f : Family (2+e) n} {x y : Fin n → ℤ}

namespace Plane

def Heavy (I : Fin n → Prop) [DecidablePred I] (z : Fin n → ℤ) :=
  #(univ.filter fun i => I i ∧ z i = 1) ≤ 8 →
    ∀ t : ℤ, 0 ≤ t → t ≤ 2 → 5 ≤ #(univ.filter fun i => I i ∧ z i = t)

theorem heavy_counts {a b c u v w : ℕ}
    (hu : u ≤ 9) (hv : v ≤ 9) (hw : w ≤ 9) (ha : 2*(b+c+u) < n)
    (hb : 2*(a+c+v) < n) (hc : 2*(a+b+w) < n)
    (total : a+b+c+u+v+w = n) (hh : 43 ≤ n) :
    5 ≤ u ∧ (u ≤ 8 → 5 ≤ b ∧ 5 ≤ c) := by omega

private theorem heavy_case {I : Fin n → Prop} [DecidablePred I] {z : Fin n → ℤ}
    {a b c d e f : ℤ}
    (h0 : ∀ i, I i ∧ z i = 0 ↔ x i = a ∧ y i = b)
    (h2 : ∀ i, I i ∧ z i = 2 ↔ x i = c ∧ y i = d)
    (h1 : ∀ i, I i ∧ z i = 1 ↔ x i = e ∧ y i = f)
    (cases : 5 ≤ pop x y e f ∧
      (pop x y e f ≤ 8 → 5 ≤ pop x y a b ∧ 5 ≤ pop x y c d)) :
    Heavy I z := by
  have key (p a b : ℤ) (hp : ∀ i, I i ∧ z i = p ↔ x i = a ∧ y i = b) :
      (univ.filter fun i => I i ∧ z i = p).card = pop x y a b :=
    congrArg Finset.card (filter_congr (fun i _ => hp i))
  intro h t ht ht'
  rw [key _ _ _ h1] at h
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl
  · rw [key _ _ _ h0]
    exact (cases.2 h).1
  · rw [key _ _ _ h1]
    exact cases.1
  · rw [key _ _ _ h2]
    exact (cases.2 h).2

end Plane

theorem Base.heavy_from_centers (B : Base f 2) (fr : Frame (B.b 0) (B.b 1) x y)
    (h : Triangle x y) (hn : L (2+e) < n) (st1 : Stabilizes (e+1))
    (hh : 43 ≤ n) (h11 : pop x y 1 1 ≤ 9) (h01 : pop x y 0 1 ≤ 9) (h10 : pop x y 1 0 ≤ 9) :
    Heavy (fun i => y i = 0) x ∧ Heavy (fun i => x i = 0) y ∧
    Heavy (fun i => x i + y i = 2) x := by
  have hA := B.side_limit fr st1 hn (fun i => x i+y i=2) x 1 0 (-1) 2
    (by intro i _; ring) (by intro i hi; omega)
  have hB := B.side_limit fr st1 hn (fun i => x i=0) y 0 0 1 0
    (by intro i hi; omega) (by intro i _; ring)
  have hC := B.side_limit fr st1 hn (fun i => y i=0) x 1 0 0 0
    (by intro i _; ring) (by intro i hi; omega)
  have ma : pop x y 0 2 + pop x y 2 0 + pop x y 1 1 =
      (univ.filter fun i => x i+y i=2).card :=
    side_total (fun i => by have := h.1 i; omega) (by decide)
  have mb : pop x y 0 0 + pop x y 0 2 + pop x y 0 1 =
      (univ.filter fun i => x i=0).card :=
    side_total (fun i => by have := h.1 i; omega) (by decide)
  have mc : pop x y 0 0 + pop x y 2 0 + pop x y 1 0 =
      (univ.filter fun i => y i=0).card :=
    side_total (fun i => by have := h.1 i; omega) (by decide)
  rw [← ma] at hA
  rw [← mb] at hB
  rw [← mc] at hC
  have ht := h.total
  have A := heavy_counts (a:=pop x y 0 0) (b:=pop x y 0 2) (c:=pop x y 2 0)
    h11 h10 h01 hA hC hB (by omega) hh
  have B' := heavy_counts (a:=pop x y 2 0) (b:=pop x y 0 0) (c:=pop x y 0 2)
    h01 h11 h10 hB (by omega) (by omega) (by omega) hh
  have C := heavy_counts (a:=pop x y 0 2) (b:=pop x y 0 0) (c:=pop x y 2 0)
    h10 h11 h01 hC hA (by omega) (by omega) hh
  refine ⟨heavy_case ?_ ?_ ?_ C,heavy_case ?_ ?_ ?_ B',heavy_case ?_ ?_ ?_ A⟩ <;>
    intro i <;> omega

theorem Base.heavy (B : Base f 2) (fr : Frame (B.b 0) (B.b 1) x y)
    (h : Triangle x y) (hn : L (2+e) < n) (st : Stabilizes e) (st1 : Stabilizes (e+1))
    (hh : 43 ≤ n) (cap : L e ≤ 9) :
    Heavy (fun i => y i = 0) x ∧ Heavy (fun i => x i = 0) y ∧
    Heavy (fun i => x i + y i = 2) x := by
  have le (a b) := (B.site_cap fr st a b).trans cap
  exact B.heavy_from_centers fr h hn st1 hh (le 1 1) (le 0 1) (le 1 0)

assert_kernel_only Plane.heavy_counts
assert_kernel_only Base.heavy_from_centers
assert_kernel_only Base.heavy
end Zakharov.Family
