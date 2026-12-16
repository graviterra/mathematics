import TetraStereo.Combinatorics.SmallPlane
import TetraStereo.Combinatorics.GeoLineCap

/-!
# Point and line bounds in an integral lift of a three-dimensional chart

The transverse coordinates have arbitrary size. A midpoint line has an
integral parameter on the occupied sites even if one or more are absent.
Restricting the transverse coordinates and adjoining that parameter
preserves the intrinsic comparison test.
-/
namespace Zakharov.ParityCube
open Finset Cover Ten
open scoped Classical

variable {n : ℕ} {Y : Configuration (Fin n) 3} {Z : Configuration (Fin n) 2}
  (hu : UnitConfig (fun i => Fin.append (Z i) (Y i)))
include hu

theorem point (a : Ten.Point) : pop Y a ≤ 4 := by
  let S := univ.filter fun i => Y i = a
  let f : Fin S.card ↪ Fin n := S.equivFin.symm.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩
  have he (i) : Y (f i) = a := (mem_filter.mp (S.equivFin.symm i).property).2
  have hz : UnitConfig (fun i => Z (f i)) := by
    intro w hw
    apply unit_reindex hu f w
    intro j
    cases j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hw j
    | right j => simpa only [Fin.append_right,he] using w.constant (a j)
  rw [← L_two]
  exact le_csSup (lBounded 2) ⟨_,hz⟩

theorem line (a m z : Ten.Point)
    (ne : a ≠ m ∧ a ≠ z ∧ m ≠ z) (mid : ∀ j, a j + z j = 2 * m j) :
    pop Y m ≤ limit (pop Y a) (pop Y z) := by
  let S := univ.filter fun i => Y i = a ∨ Y i = m ∨ Y i = z
  let v : Row (Fin n) := fun i => (if Y i = z then 1 else 0) - (if Y i = a then 1 else 0)
  have length : #S = pop Y a + pop Y m + pop Y z := by
    have eq (i : Fin n) : (if Y i = a ∨ Y i = m ∨ Y i = z then 1 else 0 : ℕ) =
        (if Y i = a then 1 else 0) + (if Y i = m then 1 else 0) + (if Y i = z then 1 else 0) := by
      by_cases ha : Y i = a
      · simp [ha,ne.1,ne.2.1]
      by_cases hm : Y i = m
      · simp [hm,ne.1.symm,ne.2.2]
      simp [ha,hm]
    simpa only [S,pop,sum_add_distrib,sum_boole,Nat.cast_id] using
      sum_congr (s₁:=univ) rfl (fun i _ => eq i)
  have total : ∑ i ∈ S, v i = (pop Y z : ℤ) - pop Y a := by
    have eq (i : Fin n) : (if Y i = a ∨ Y i = m ∨ Y i = z then v i else 0) = v i := by
      by_cases hi : Y i = a ∨ Y i = m ∨ Y i = z
      · exact if_pos hi
      · rw [if_neg hi]
        push_neg at hi
        simp [v,hi.1,hi.2.2]
    unfold S
    rw [sum_filter]
    simp only [eq,v,sum_sub_distrib,sum_boole,pop]
  have param (i) (hi : i ∈ S) (j) : Y i j = m j + (z j - m j) * v i := by
    have := mid j
    rcases (mem_filter.mp hi).2 with hi|hi|hi
    · simp [v,hi,ne.2.1]; omega
    · simp [v,hi,ne.1.symm,ne.2.2]
    · simp [v,hi,ne.2.1.symm]
  have restricted {k : ℕ} (g : Fin k ≃ ↥S) :
      UnitConfig (fun i => (Fin.cons (v (g i).val) (Z (g i).val) : Fin 3 → ℤ)) := by
    let f : Fin k ↪ Fin n := g.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    intro w hw
    have hv : w.agrees (fun i => v (f i)) := by simpa [f] using hw 0
    apply unit_reindex hu f w
    intro j
    cases j using Fin.addCases with
    | left j => simpa [f] using hw j.succ
    | right j =>
      apply ((w.constant (m j)).plus (hv.scale (z j - m j))).congr
      intro i
      simp only [Fin.append_right]
      exact (param _ (g (w.left i)).property j).symm
  have le : #S ≤ 9 := by
    rw [← three_exact]
    exact le_csSup (lBounded 3) ⟨_,restricted S.equivFin.symm⟩
  have at_cap (he : #S = 9) : pop Y a % 3 = pop Y z % 3 := by
    let g : Fin 9 ≃ ↥S := (finCongr he.symm).trans S.equivFin.symm
    obtain ⟨f,hf⟩ := Last.family_of_integral (restricted g)
    have hd := nine_sum Slice.Spatial.Grid.solid f (fun i => v (g i).val)
      (hf _ ⟨0,fun j => if j = 0 then 1 else 0,fun i => by simp⟩)
    have eq : ∑ i : Fin 9, v (g i).val = ∑ i ∈ S, v i := by
      calc
        _ = ∑ i : ↥S, v i.val := Fintype.sum_equiv g _ _ (fun i => rfl)
        _ = _ := Finset.sum_attach S v
    rw [eq,total] at hd
    omega
  apply le_min (point hu m)
  split <;> omega

assert_kernel_only point
assert_kernel_only line
end Zakharov.ParityCube
