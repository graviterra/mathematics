import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The rational four-error lemma, its exact first-layer consequence, and the
scalar steps used after the flag and counting arguments in the written proof. -/

namespace Graviterra.Nested
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Three through-g relations and one extra decomposition suffice.
The relations at e and f do not require the other summands to be small. -/
theorem fourError (X Y Z D E F G : Submodule ℚ V)
    (hy : Y ⊓ ((X ⊔ Z) ⊔ E) = ⊥) (hx : X ⊓ ((Y ⊔ Z) ⊔ F) = ⊥)
    (hg : G ⊓ ((D ⊔ E) ⊔ F) = ⊥)
    {g d e f x y z : V} (hG : g ∈ G) (hD : d ∈ D) (hE : e ∈ E) (hF : f ∈ F)
    (hX : x ∈ X) (hY : y ∈ Y) (hZ : z ∈ Z)
    (hd : d + z = g) (he : e + y = g) (hf : f + x = g)
    (hxy : d ∈ X ⊔ Y) : g = 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hxy
  have by0 : b - y = 0 := by
    have eq : b - y = e - (a + z) := by
      rw [show e = g - y from eq_sub_of_add_eq he, ← hd, ← hab]
      abel
    have mem : b - y ∈ (X ⊔ Z) ⊔ E := by
      rw [eq]
      exact ((X ⊔ Z) ⊔ E).sub_mem (Submodule.mem_sup_right hE)
        (Submodule.mem_sup_left (Submodule.add_mem_sup ha hZ))
    have hm : b - y ∈ Y ⊓ ((X ⊔ Z) ⊔ E) := ⟨Y.sub_mem hb hY, mem⟩
    rwa [hy, Submodule.mem_bot] at hm
  have ax0 : a - x = 0 := by
    have eq : a - x = f - (b + z) := by
      rw [show f = g - x from eq_sub_of_add_eq hf, ← hd, ← hab]
      abel
    have mem : a - x ∈ (Y ⊔ Z) ⊔ F := by
      rw [eq]
      exact ((Y ⊔ Z) ⊔ F).sub_mem (Submodule.mem_sup_right hF)
        (Submodule.mem_sup_left (Submodule.add_mem_sup hb hZ))
    have hm : a - x ∈ X ⊓ ((Y ⊔ Z) ⊔ F) := ⟨X.sub_mem ha hX, mem⟩
    rwa [hx, Submodule.mem_bot] at hm
  have twice : (2 : ℚ) • g = d + e + f := by
    rw [two_smul, show f = g - x from eq_sub_of_add_eq hf,
        show e = g - y from eq_sub_of_add_eq he, ← hd, ← hab,
        sub_eq_zero.mp ax0, sub_eq_zero.mp by0]
    abel
  have hm : (2 : ℚ) • g ∈ G ⊓ ((D ⊔ E) ⊔ F) := by
    refine ⟨G.smul_mem _ hG, ?_⟩
    rw [twice]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hD hE) hF
  rw [hg, Submodule.mem_bot] at hm
  simpa [smul_smul] using congrArg (fun u : V => (2 : ℚ)⁻¹ • u) hm

/-- On a first layer this contradicts any surviving g-direction. -/
theorem firstLayer (X Y Z D E F G : Submodule ℚ V)
    (hy : Y ⊓ ((X ⊔ Z) ⊔ E) = ⊥) (hx : X ⊓ ((Y ⊔ Z) ⊔ F) = ⊥)
    (hg : G ⊓ ((D ⊔ E) ⊔ F) = ⊥)
    (h1 : G ≤ D ⊔ Z) (h2 : G ≤ E ⊔ Y) (h3 : G ≤ F ⊔ X)
    (h4 : D ≤ X ⊔ Y) : G = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hG
  obtain ⟨d, hd, z, hz, hdz⟩ := Submodule.mem_sup.mp (h1 hG)
  obtain ⟨e, he, y, hy', hey⟩ := Submodule.mem_sup.mp (h2 hG)
  obtain ⟨f, hf, x, hx', hfx⟩ := Submodule.mem_sup.mp (h3 hG)
  rw [Submodule.mem_bot]
  exact
    (fourError X Y Z D E F G hy hx hg hG hd he hf hx' hy' hz hdz hey hfx (h4 hd))

/-- Four uniform incidence terms after summing over the 168 bases. -/
theorem averagedErrors (r e : ℝ) (h : 24 * r ≤ 4 * 8 * e) :
    3 * r / 4 ≤ e := by linarith

/-- The cancellation of the two rank deficits after averaging along a line. -/
theorem lineMean (a b c d e f : ℝ) (ha : a ≤ 2*(d+e))
    (hb : b ≤ 2*(e+f)) (hc : c ≤ 2*(f+d)) :
    a+b+c ≤ 4*(d+e+f) := by linarith

/-- Without quotienting out the common point. -/
theorem weightedGap (D delta : ℝ)
    (h : (3 / 2 * (7 : ℝ))^2 ≤ D * (24 * 7))
    (h' : D ≤ 336 * delta) : 1 / 512 ≤ delta := by linarith

/-- Removing the common point saves half the squared norm budget. -/
theorem quotientGap (D delta : ℝ)
    (h : (3 / 2 * (7 : ℝ))^2 ≤ D * (12 * 7))
    (h' : D ≤ 336 * delta) : 1 / 256 ≤ delta := by linarith

/-- Transfer the triple-sum estimate to the common incidence diagnostic. -/
theorem totalDefect (d a b c : ℝ) (h : d ≤ 6 - 2*(a + b + c)) :
    d ≤ 2*((1-a)+(1-b)+(1-c)) := by linarith

/-- A chain of three nested positive layers. The same formula applies to
negative layers in reversed dual order. -/
theorem chainMoment (a b c x y z : ℝ) :
    (a-b)*(x-y) + (a-b)*(y-z) + (a-b)*z +
    (b-c)*(x-y) + 2*(b-c)*(y-z) + 2*(b-c)*z +
    c*(x-y) + 2*c*(y-z) + 3*c*z = a*x+b*y+c*z := by ring


/-- Once the direct and dual comparisons have been estimated, convergence
of all four sequences of changes of splitting is impossible. -/
theorem transportTail (e m d p r : ℝ)
    (motion : 1 / 2 ≤ m) (square : m ≤ d+p+r)
    (direct : d ≤ 2*e) (first : p ≤ d+3*e) (second : r ≤ d+3*e) :
    1 / 24 ≤ e := by linarith

/-- The two signed 28-frame sums each count every point 12 times. -/
theorem anchorBudget (plus minus C D : ℝ)
    (h : 14*C = plus+minus)
    (hD : D ≤ 2*((28*6-2*12*plus)+(28*6-2*12*minus))) :
    D ≤ 672*(1-C) := by linarith

end Graviterra.Nested

#print axioms Graviterra.Nested.fourError
#print axioms Graviterra.Nested.firstLayer
#print axioms Graviterra.Nested.averagedErrors
#print axioms Graviterra.Nested.lineMean
#print axioms Graviterra.Nested.weightedGap
#print axioms Graviterra.Nested.quotientGap
#print axioms Graviterra.Nested.totalDefect
#print axioms Graviterra.Nested.chainMoment
#print axioms Graviterra.Nested.transportTail
#print axioms Graviterra.Nested.anchorBudget
