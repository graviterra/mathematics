import TetraStereo.Combinatorics.InteriorCoordinates
import TetraStereo.Combinatorics.RatioFourteen
import TetraStereo.Combinatorics.ShortMinors

/-! # Transfer of the modular five-label frame to real coordinates

Nonvanishing of a maximal minor after reduction witnesses a nonzero
integer determinant and hence a nonzero real determinant.
-/
namespace Zakharov.Interior
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical

theorem lift_frame {ι J : Type} [Fintype ι] [Fintype J] {p : ℕ} [Fact p.Prime]
    (A : Matrix ι J ℤ) (h : LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row) :
    LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).row := by
  obtain ⟨c,_,hc⟩ := ShortMinors.exists_minor _ h
  apply ShortMinors.independent_of_minor _ c
  have cast (K : Type) [Field K] : ((A.submatrix id c).det : K) =
      ((A.map (Int.castRingHom K)).submatrix id c).det := (Int.castRingHom K).map_det _
  rw [←cast] at hc ⊢
  exact fun he => hc (by rw [Int.cast_eq_zero.mp he,Int.cast_zero])

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {X : Configuration ι 4} {q : Space p 4} {w h : ι → ZMod p}

theorem real_frame (hw : Ratio.Eval (reduce p X) q w) (hv : Hollow p (reduce p X))
    (fresh : ∀ i, reduce p X i ≠ q) (kill : Kills (reduce p X) h 4) (ne : h ≠ 0)
    (S : Finset ι) (small : S.card ≤ 5) : Frame (fun i => column (X i)) S := by
  let A : Matrix ↥S (Option (Fin 4)) ℤ := Matrix.of fun i j => j.elim 1 (X i.val)
  change LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).row
  apply lift_frame (p:=p)
  rw [Fintype.linearIndependent_iff]
  intro u hu i
  let d (a : ι) := if ha : a ∈ S then u ⟨a,ha⟩ else 0
  have off (a) (ha : a ∉ S) : d a = 0 := by simp [d,ha]
  have moment (j : Option (Fin 4)) :
      ∑ a, d a * j.elim 1 (reduce p X a) = 0 := by
    rw [←sum_subset (subset_univ S) (show ∀ a ∈ univ, a ∉ S →
      d a * j.elim 1 (reduce p X a) = 0 from fun a _ ha => by simp [off a ha]),←sum_attach]
    have de (a : ↥S) : d a.val = u a := by simp [d,a.property]
    have hz := congrFun hu j
    cases j <;> simpa [A,Matrix.row,sum_apply,reduce,de] using hz
  have kd : Kills (reduce p X) d 2 := by
    intro l hl
    cases l with
    | nil => simpa [mon] using moment none
    | cons j l =>
      have e : l = [] := List.length_eq_zero_iff.mp (by simp at hl;omega)
      subst l
      simpa [mon] using moment (some j)
  simpa [d,i.property] using hw.affine_five hv fresh kill ne S small kd off i.val

assert_kernel_only lift_frame
assert_kernel_only real_frame
#print axioms Zakharov.Interior.real_frame
end Zakharov.Interior
