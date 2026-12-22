import TetraStereo.Gaussian.ShearCuts

/-!
# Graviterra — polarity of a Gaussian frame at finite depth

The standard pairing of exterior words can be computed in any frame
provided its partner uses the transpose of the inverse frame. In these
coordinates orthogonality to a weighted upper space means vanishing
on precisely its retained words, including ties at the threshold.
-/

noncomputable section
namespace Graviterra.Gaussian.Polarity

open Function Shear
open scoped Matrix
variable {N m : ℕ}

def dualFrame (F : Frame N) : Frame N where
  basis := F.dualᵀ
  dual := F.basisᵀ
  right := by rw [← Matrix.transpose_mul,F.right,Matrix.transpose_one]
  left := by rw [← Matrix.transpose_mul,F.left,Matrix.transpose_one]

theorem move (A : Mat N) (x y : Coords N m) :
    (∑ w, run m A x w * y w) = ∑ w, x w * run m Aᵀ y w := by
  simp only [run_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change tp m A i j * x j * y i = x j * (tp m A i j * y i)
  ac_rfl

def basic (N m : ℕ) : Stage N m →+ Stage N m →+ R N where
  toFun x := {
    toFun y := ∑ w, read N m x w * read N m y w
    map_zero' := by simp
    map_add' := by intros; simp [mul_add,Finset.sum_add_distrib] }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]

theorem basic_symmetry (x y : Stage N m) : basic N m x y = basic N m y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem basic_nondegenerate (x : Stage N m) (h : ∀ y, basic N m x y = 0) : x = 0 := by
  apply (read_bijective N m).1
  rw [map_zero]
  funext i
  obtain ⟨y,hy⟩ := (read_bijective N m).2 (Pi.single i 1)
  have e := h y
  change (∑ w, read N m x w * read N m y w) = 0 at e
  rw [hy,Finset.sum_eq_single i] at e
  · simpa only [Pi.single_eq_same,mul_one] using e
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne,mul_zero]
  simp

theorem in_frame (F : Frame N) (x y : Stage N m) :
    basic N m x y = ∑ w, F.coords m x w * (dualFrame F).coords m y w := by
  change (∑ w, read N m x w * read N m y w) =
    ∑ w, run m F.dual (read N m x) w * run m F.basisᵀ (read N m y) w
  rw [move,run_mul,← Matrix.transpose_mul,F.right,Matrix.transpose_one,run_one]

theorem orthogonal (F : Adapted N m) (y : Stage N m) :
    (∀ x ∈ F.upper, basic N m x y = 0) ↔
    ∀ w, F.threshold ≤ F.score.value w → (dualFrame F.toFrame).coords m y w = 0 := by
  constructor
  · intro h i hi
    obtain ⟨x,hx⟩ := (F.coords_bijective m).2 (Pi.single i 1)
    have a : x ∈ F.upper := by
      intro w hw
      have ne : w ≠ i := fun e => hi.not_gt (e ▸ hw)
      rw [hx,Pi.single_eq_of_ne ne]
    have e := h x a
    rw [in_frame F.toFrame,hx,Finset.sum_eq_single i] at e
    · simpa only [Pi.single_eq_same,one_mul] using e
    · intro j _ ne
      rw [Pi.single_eq_of_ne ne,zero_mul]
    simp
  intro h x hx
  rw [in_frame F.toFrame]
  refine Finset.sum_eq_zero fun w _ => ?_
  rcases lt_or_ge (F.score.value w) F.threshold with a|a
  · rw [hx w a,zero_mul]
  rw [h w a,mul_zero]

#print axioms dualFrame
#print axioms move
#print axioms basic_symmetry
#print axioms basic_nondegenerate
#print axioms in_frame
#print axioms orthogonal

end Graviterra.Gaussian.Polarity
end
