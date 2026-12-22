import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Graviterra — finite orthogonality with cyclic coefficients

Sum a primitive character in either order. A separating biadditive
form on the alphabet yields the required annihilator count in every
finite arity, without a field assumption on the coefficients.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Negative.Grid

open Set Function
variable {V G I : Type} [AddCommGroup V] [AddCommGroup G]

def dot (b : V →+ V →+ G) [Fintype I] (u w : I → V) := ∑ j, b (u j) (w j)

def annihilator (b : V →+ V →+ G) [Fintype I] (P : AddSubgroup (I → V)) :
    AddSubgroup (I → V) where
  carrier := {w | ∀ u ∈ P, dot b u w = 0}
  zero_mem' := by intro u _; simp [dot]
  add_mem' := by
    intro w z hw hz u hu
    simp only [dot,Pi.add_apply,map_add,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (hw u hu) (hz u hu)).trans (add_zero _)
  neg_mem' := by
    intro w hw u hu
    simp only [dot,Pi.neg_apply,map_neg,Finset.sum_neg_distrib]
    exact (congrArg Neg.neg (hw u hu)).trans neg_zero

def Separates (b : V →+ V →+ G) : Prop := ∀ u, (∀ w, b u w = 0) → u = 0

def Balanced (b : V →+ V →+ G) : Prop :=
  ∀ {I : Type} [Fintype I] (P : AddSubgroup (I → V)),
    Nat.card P * Nat.card (annihilator b P) = Nat.card (I → V)

theorem dot_separates {b : V →+ V →+ G} (h : Separates b) [Fintype I]
    (u : I → V) (zero : ∀ w, dot b u w = 0) : u = 0 := by
  classical
  funext i
  apply h
  intro w
  have a := zero (Pi.single i w)
  rw [dot,Finset.sum_eq_single i] at a
  · simpa only [Pi.single_eq_same] using a
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne,map_zero]
  simp

open scoped Classical in
theorem character_sum [Fintype V] (χ : AddChar G ℂ) (inj : Injective χ) (f : V →+ G) :
    (∑ u, χ (f u)) = if (∀ u, f u = 0) then (Fintype.card V : ℂ) else 0 := by
  classical
  let ψ := χ.compAddMonoidHom f
  have eq : ψ = 0 ↔ ∀ u, f u = 0 := by
    constructor
    · intro e u
      apply inj
      exact (show ψ u = 1 from DFunLike.congr_fun e u).trans χ.map_zero_eq_one.symm
    intro h
    apply DFunLike.ext
    intro u
    exact (congrArg χ (h u)).trans χ.map_zero_eq_one
  change (∑ u, ψ u) = _
  rw [AddChar.sum_eq_ite]
  exact if_congr eq rfl rfl

theorem balance [Finite V] {b : V →+ V →+ G} (h : Separates b)
    (χ : AddChar G ℂ) (inj : Injective χ) : Balanced b := by
  intro I _ P
  classical
  letI := Fintype.ofFinite V
  let H := annihilator b P
  let F (u : P) (w : I → V) := χ (dot b u.val w)
  have row (u : P) : (∑ w, F u w) = if u = 0 then (Fintype.card (I → V) : ℂ) else 0 := by
    let f : (I → V) →+ G := {
      toFun := dot b u.val
      map_zero' := by simp [dot]
      map_add' := by intros; simp [dot,Finset.sum_add_distrib] }
    have e : (∀ w, f w = 0) ↔ u = 0 := by
      refine ⟨fun a => Subtype.ext (dot_separates h _ a),?_⟩
      rintro rfl w
      simp [f,dot]
    exact (character_sum χ inj f).trans (if_congr e rfl rfl)
  have col (w : I → V) : (∑ u, F u w) = if w ∈ H then (Fintype.card P : ℂ) else 0 := by
    let g : P →+ G := {
      toFun u := dot b u.val w
      map_zero' := by simp [dot]
      map_add' := by intros; simp [dot,Finset.sum_add_distrib] }
    have e : (∀ u, g u = 0) ↔ w ∈ H :=
      ⟨fun a u hu => a ⟨u,hu⟩,fun a u => a _ u.property⟩
    exact (character_sum χ inj g).trans (if_congr e rfl rfl)
  have eq : (Fintype.card P : ℂ) * Fintype.card H = Fintype.card (I → V) := by
    calc
      _ = ∑ w, ∑ u, F u w := by
        simp_rw [col]
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
        rw [Fintype.card_subtype (fun w => w ∈ H)]
      _ = _ := by rw [Finset.sum_comm]; simp [row]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact_mod_cast eq

theorem cyclic [Finite V] {n : ℕ} [NeZero n] {b : V →+ V →+ ZMod n}
    (h : Separates b) : Balanced b := balance h ZMod.stdAddChar ZMod.injective_stdAddChar

#print axioms dot_separates
#print axioms character_sum
#print axioms balance
#print axioms cyclic

end Graviterra.ScalarIteration.Negative.Grid
end
