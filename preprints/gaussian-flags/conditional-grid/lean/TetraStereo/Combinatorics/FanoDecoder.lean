import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

/-! Explicit reconstruction from seven line errors.
Inputs are the coordinate projections of the four frames and the seven
residuals, recorded below as equations, in an arbitrary abelian group. -/
namespace Graviterra.FanoDecoder
variable {V : Type*} [AddCommGroup V]
local notation "M" => V →+ V

/-- The input equations come from projecting onto A,B,C within ABC and
onto G along E+F. All terms are ambient group elements. -/
theorem recover (x y z w : M) (g f e d u v t i j k l : V)
    (split : x g + y g + z g = g) (target : w g = g)
    (first : x (g - f - u) = g - f - u)
    (second : y (g - e - v) = g - e - v)
    (third : z (g - d - t) = g - d - t)
    (fourth : x (f - i) = 0) (fifth : y (e - j) = 0)
    (sixth : z (d - k) = 0) (seventh : w (d - l) = 0)
    (off₁ : w f = 0) (off₂ : w e = 0) :
    w ((u - x u) + (v - y v) + (t - z t) - x i - y j - z k + l) = g + g := by
  have h₁ : u - x u - x i = g - f - x g := by
    simp only [map_sub] at first fourth
    rw [sub_eq_zero.mp fourth] at first
    calc
      _ = (x g - x i - x u) + u - x g := by abel
      _ = _ := by rw [first]; abel
  have h₂ : v - y v - y j = g - e - y g := by
    simp only [map_sub] at second fifth
    rw [sub_eq_zero.mp fifth] at second
    calc
      _ = (y g - y j - y v) + v - y g := by abel
      _ = _ := by rw [second]; abel
  have h₃ : t - z t - z k = g - d - z g := by
    simp only [map_sub] at third sixth
    rw [sub_eq_zero.mp sixth] at third
    calc
      _ = (z g - z k - z t) + t - z g := by abel
      _ = _ := by rw [third]; abel
  have aux :
      (u - x u) + (v - y v) + (t - z t) - x i - y j - z k + l =
      g + g - f - e - (d - l) := by
    calc
      _ = (u - x u - x i) + (v - y v - y j) + (t - z t - z k) + l := by abel
      _ = g + g + g - (x g + y g + z g) - f - e - (d - l) := by rw [h₁,h₂,h₃]; abel
      _ = _ := by rw [split]; abel
  rw [aux, map_sub, seventh, map_sub, off₂, map_sub, off₁, map_add, target]
  simp

/-- The decoder is an additive map on the entire product. -/
def decode (x y z w : M) : (Fin 7 → V) →+ V where
  toFun a := w ((a 0 - x (a 0)) + (a 1 - y (a 1)) + (a 2 - z (a 2)) -
    x (a 3) - y (a 4) - z (a 5) + a 6)
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, map_add x, map_add y, map_add z]
    rw [← map_add w]
    congr 1
    abel

/-- If all seven symbols belong to the specified error subgroups, the image
of doubling is inside the decoder image of their product. -/
theorem factor (x y z w : M) (G : AddSubgroup V) (Q : Fin 7 → AddSubgroup V)
    (a : G →+ (Fin 7 → V)) (mem : ∀ g i, a g i ∈ Q i)
    (f e d : G →+ V)
    (coord : ∀ g : G, x g + y g + z g = g)
    (target : ∀ g : G, w g = g)
    (h₁ : ∀ g : G, x (g.val - f g - a g 0) = g.val - f g - a g 0)
    (h₂ : ∀ g : G, y (g.val - e g - a g 1) = g.val - e g - a g 1)
    (h₃ : ∀ g : G, z (g.val - d g - a g 2) = g.val - d g - a g 2)
    (h₄ : ∀ g, x (f g - a g 3) = 0) (h₅ : ∀ g, y (e g - a g 4) = 0)
    (h₆ : ∀ g, z (d g - a g 5) = 0) (h₇ : ∀ g, w (d g - a g 6) = 0)
    (hf : ∀ g, w (f g) = 0) (he : ∀ g, w (e g) = 0) :
    ∃ L : G →+ (∀ i, ↥(Q i)), ∃ R : (∀ i, ↥(Q i)) →+ V,
      ∀ g : G, R (L g) = g.val + g.val := by
  let L : G →+ (∀ i, ↥(Q i)) :=
    { toFun := fun g i => ⟨a g i, mem g i⟩
      map_zero' := by ext i; simp
      map_add' := by intro b c; ext i; simp }
  let inc : (∀ i, ↥(Q i)) →+ (Fin 7 → V) :=
    { toFun := fun v i => (v i).val
      map_zero' := rfl
      map_add' := by intros; rfl }
  refine ⟨L, (decode x y z w).comp inc, ?_⟩
  intro g
  exact recover x y z w g.val (f g) (e g) (d g) (a g 0) (a g 1) (a g 2)
    (a g 3) (a g 4) (a g 5) (a g 6) (coord g) (target g)
    (h₁ g) (h₂ g) (h₃ g) (h₄ g) (h₅ g) (h₆ g) (h₇ g) (hf g) (he g)

end Graviterra.FanoDecoder
#print axioms Graviterra.FanoDecoder.recover
#print axioms Graviterra.FanoDecoder.factor
