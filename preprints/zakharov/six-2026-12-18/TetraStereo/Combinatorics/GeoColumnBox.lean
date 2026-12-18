import TetraStereo.Combinatorics.GeoColumnDet
import TetraStereo.Combinatorics.GeoColumnGap
import TetraStereo.Combinatorics.GeoConeMix

/-!
# A finite height window for nonprojecting configurations

At an interior integral planar point all available heights lie in
one closed unit interval. The three signed areas of a four-point
dependence control the error of affine interpolation. An integral
shear removes the integer parts of both interpolating slopes.
-/
namespace Zakharov.Slice
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

theorem rich_column (hf : Full b) (hb : InPlane b) (np : ¬ Projects b) :
    ∃ u v : ℤ, ∀ i, ∃ μ : Fin m → ℝ, Column b u v μ ∧ 1/216 ≤ μ i := by
  have inside : ¬ HollowImage ![b 0,b 1] := by
    intro h
    apply np
    refine ⟨_,horizontal_full hf,h,fun j => ?_⟩
    fin_cases j
    · exact ⟨0,![1,0,0],fun i => by simp [Fin.sum_univ_succ]⟩
    · exact ⟨0,![0,1,0],fun i => by simp [Fin.sum_univ_succ]⟩
  unfold HollowImage at inside
  push Not at inside
  obtain ⟨θ,pos,tot,z,avg,_⟩ := inside
  refine ⟨z 0,z 1,fun i => ?_⟩
  obtain ⟨μ,nn,big,total,X,Y⟩ := cone_mix (b 0) (b 1) (fun i => (hb i).1)
    (fun i => (hb i).2) (z 0) (z 1) θ pos tot (avg 0) (avg 1) i
  exact ⟨μ,⟨nn,total,X,Y⟩,big⟩

theorem height_bound (hf : Full b) (ho : HollowImage b) (hb : InPlane b)
    (np : ¬ Projects b) : ∃ M : Move, M.ok ∧ InPlane (M.rows b) ∧
      ∀ i, |M.rows b 2 i| ≤ 187488 := by
  obtain ⟨u,v,strong⟩ := rich_column hf hb np
  have nonempty : Nonempty (Fin m) := by
    by_contra! empty
    have := (hf 1 0 (fun i => (isEmptyElim i))).1
    contradiction
  obtain ⟨o⟩ := nonempty
  obtain ⟨i,j,ne⟩ := triangle_basis hf o
  let D := minor b o i j
  let A := delta b o i 2 * delta b o j 1 - delta b o j 2 * delta b o i 1
  let B := delta b o j 2 * delta b o i 0 - delta b o i 2 * delta b o j 0
  let c := (A/D)*b 0 o + (B/D)*b 1 o - b 2 o
  refine ⟨adjust (A/D) (B/D) c,adjust_ok _ _ _,?_,fun k => ?_⟩
  · intro k
    simpa [Move.rows,Move.apply,adjust,Fin.sum_univ_succ] using hb k
  have d1 := minor_abs hb o i j
  have d2 := minor_abs hb o k j
  have d3 := minor_abs hb o i k
  have gap := four_gap ho strong k i j o D (-(minor b o k j)) (-(minor b o i k))
    (-D + minor b o k j + minor b o i k)
    (by unfold D; omega) (by rw [abs_neg]; omega) (by rw [abs_neg]; omega)
    (by unfold D; rw [abs_le] at *; omega) (by ring)
    (by
      intro r hr
      unfold D minor delta
      rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;> ring)
  have id : D*delta b o k 2 - A*delta b o k 0 - B*delta b o k 1 =
      D*b 2 k + -(minor b o k j)*b 2 i + -(minor b o i k)*b 2 j +
        (-D+minor b o k j+minor b o i k)*b 2 o := by
    unfold D A B minor delta
    ring
  rw [← id] at gap
  have h := residue_bound ne d1 (delta_abs hb o k 0 (by decide))
    (delta_abs hb o k 1 (by decide)) gap
  have eq : (adjust (A/D) (B/D) c).rows b 2 k =
      delta b o k 2 - A/D * delta b o k 0 - B/D * delta b o k 1 := by
    simp [Move.rows,Move.apply,adjust,Fin.sum_univ_succ,c,delta]
    ring
  rw [eq]
  exact h

assert_kernel_only rich_column
assert_kernel_only height_bound
end Zakharov.Slice
