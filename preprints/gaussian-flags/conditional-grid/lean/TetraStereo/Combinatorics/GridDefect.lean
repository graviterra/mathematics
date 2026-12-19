import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-! The 72 rank tests for the eight-outcome matching grid.
The input is the graph-coordinate reduction. Alternating signs allow the
linear algebra to be checked over arbitrary fields, even though the intended
geometric application takes place in characteristic two. -/

namespace Graviterra.GridDefect
open Module LinearMap
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
local notation "E" => Module.End K V
local notation "d" => finrank K V

def r (A : E) := finrank K (LinearMap.range A)
def q (A : E) := A * A + A

lemma plus (A B : E) : r (A + B) ≤ r A + r B := by
  unfold r
  have h := Submodule.finrank_mono (LinearMap.range_add_le A B)
  have g := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
  omega

lemma minus (A B : E) : r (A - B) ≤ r A + r B := by
  rw [sub_eq_add_neg]
  have h := plus A (-B)
  have b : LinearMap.range (-B) = LinearMap.range B := by
    ext x
    constructor <;> rintro ⟨y, rfl⟩ <;> exact ⟨-y, by simp⟩
  unfold r at *
  rw [b] at h
  exact h

lemma residual (A : E) : r (q A) + d ≤ r A + r (A + 1) := by
  have h : LinearMap.range (q A) ≤ LinearMap.range A ⊓ LinearMap.range (A+1) := by
    apply le_inf
    · rw [show q A = A * (A+1) by unfold q; noncomm_ring]
      exact LinearMap.range_comp_le_range _ _
    · rw [show q A = (A+1) * A by unfold q; noncomm_ring]
      exact LinearMap.range_comp_le_range _ _
  have t : LinearMap.range A ⊔ LinearMap.range (A+1) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    have u := Submodule.add_mem_sup
      (show -A x ∈ LinearMap.range A from (LinearMap.range A).neg_mem ⟨x,rfl⟩)
      (show (A+1) x ∈ LinearMap.range (A+1) from ⟨x,rfl⟩)
    simpa [LinearMap.add_apply, Module.End.one_apply] using u
  have g := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range (A+1))
  rw [t, finrank_top] at g
  unfold r
  have i := Submodule.finrank_mono h
  omega

/-- The mixed terms disappear without any commutativity of the three maps. -/
lemma six (P Q R : E) :
    r (q R) ≤ r (q (P+R)) + r (q P) + (r (q (Q+R)) + r (q Q)) +
      (r (q (P+Q+R)) + r (q (P+Q))) := by
  let f := fun A : E => q (A+R) - q A
  rw [show q R = f P + f Q - f (P+Q) by unfold f q; noncomm_ring]
  exact (minus _ _).trans (Nat.add_le_add
    ((plus _ _).trans (Nat.add_le_add (minus _ _) (minus _ _))) (minus _ _))

def pairCost (A : E) := r A + r (A+1)
def cost (P Q R : E) := pairCost (P+R) + pairCost P + pairCost (Q+R) +
  pairCost Q + pairCost (P+Q+R) + pairCost (P+Q)

/-- D = T+1, R = T⁻¹. -/
lemma twelve (D P Q R : E) (h : (D-1)*R = 1) (hs : LinearMap.range R = ⊤) :
    r D + 6*d ≤ cost P Q R := by
  have g : q R = D * R * R := by
    have j : D*R = 1+R := by rw [sub_mul, one_mul] at h; exact sub_eq_iff_eq_add.mp h
    rw [j]; unfold q; noncomm_ring
  have e : r (q R) = r D := by
    rw [g]; unfold r
    rw [show LinearMap.range (D*R*R) = LinearMap.range (D*R) from
      LinearMap.range_comp_of_range_eq_top (D*R) hs,
      show LinearMap.range (D*R) = LinearMap.range D from
      LinearMap.range_comp_of_range_eq_top D hs]
  rw [← e]
  unfold cost pairCost
  linarith only [six P Q R, residual (P+R), residual P, residual (Q+R),
    residual Q, residual (P+Q+R), residual (P+Q)]

/-- A compressed coordinate system for the three quadratic monomials. -/
structure Coeff (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  xx : Module.End K V
  xy : Module.End K V
  xz : Module.End K V
  yx : Module.End K V
  yy : Module.End K V
  yz : Module.End K V
  zx : Module.End K V
  zy : Module.End K V
  zz : Module.End K V

/-- X,Y,Z denote the images of xy, xz, yz. Coordinates are indexed x,y,z. -/
def entries (c : Coeff K V) : Fin 6 → E :=
  ![c.xz,c.yy,c.zx,c.xy+c.xz+c.yy+c.yz,c.xx+c.xz+c.zx+c.zz,c.yx+c.yy+c.zx+c.zy]

def last (c : Coeff K V) :=
  c.xx+c.xy+c.xz+c.yx+c.yy+c.yz+c.zx+c.zy+c.zz

lemma six_lower (c : Coeff K V) (h : LinearMap.range (last c) = ⊤) :
    d ≤ r (entries c 0) + r (entries c 1) + r (entries c 2) +
        (r (entries c 3) + r (entries c 4) + r (entries c 5)) := by
  let f := entries c
  have eq : last c = (f 3 + f 4 + f 5) - (f 0 + f 1 + f 2) := by
    change last c = ((c.xy+c.xz+c.yy+c.yz) + (c.xx+c.xz+c.zx+c.zz) +
        (c.yx+c.yy+c.zx+c.zy)) - (c.xz+c.yy+c.zx)
    unfold last
    noncomm_ring
  have m : r (last c) = d := by unfold r; rw [h, finrank_top]
  rw [← m, eq, Nat.add_comm]
  exact (minus _ _).trans (Nat.add_le_add
    ((plus _ _).trans (Nat.add_le_add_right (plus _ _) _))
    ((plus _ _).trans (Nat.add_le_add_right (plus _ _) _)))

/-- Six times twelve normalized tests have total rank at least 37,
one more than the 36 predicted by the grid. -/
theorem grid_gap (c : Coeff K V) (h : LinearMap.range (last c) = ⊤)
    (P Q R : Fin 6 → E)
    (hR : ∀ i, (entries c i - 1) * R i = 1)
    (hs : ∀ i, LinearMap.range (R i) = ⊤) :
    37*d ≤ ∑ i, cost (P i) (Q i) (R i) := by
  have b := fun i => twelve _ (P i) (Q i) (R i) (hR i) (hs i)
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  change 37*d ≤ cost (P 0) (Q 0) (R 0) + (cost (P 1) (Q 1) (R 1) +
    (cost (P 2) (Q 2) (R 2) + (cost (P 3) (Q 3) (R 3) +
    (cost (P 4) (Q 4) (R 4) + cost (P 5) (Q 5) (R 5)))))
  linarith only [six_lower c h,b 0,b 1,b 2,b 3,b 4,b 5]

end
end Graviterra.GridDefect
#print axioms Graviterra.GridDefect.grid_gap
