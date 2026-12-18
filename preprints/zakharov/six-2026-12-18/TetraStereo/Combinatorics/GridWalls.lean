import TetraStereo.Combinatorics.SpatLayouts
import TetraStereo.Combinatorics.GeoColumnPlane

/-! Simultaneous integral bands above a unimodular triangle. -/
namespace Zakharov.Slice.Spatial.Grid
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

abbrev Box := ℤ × ℤ × ℤ
def height (b : Fin 3 → Row (Fin m)) (θ : Fin m → ℝ) := ∑ i, θ i * (b 2 i : ℝ)

def Wall (b : Fin 3 → Row (Fin m)) (p : Box) :=
  Interior b p.1 p.2.1 ∧ ∀ θ, Column b p.1 p.2.1 θ →
    (p.2.2 : ℝ) ≤ height b θ ∧ height b θ ≤ (p.2.2 : ℝ) + 1

theorem Wall.strict {p : Box} (h : Wall b p) (ho : HollowImage b)
    {θ} (col : Column b p.1 p.2.1 θ) (pos : ∀ i, 0 < θ i) :
    (p.2.2 : ℝ) < height b θ ∧ height b θ < (p.2.2 : ℝ) + 1 := by
  have miss (k : ℤ) (eq : height b θ = (k:ℝ)) : False := by
    apply ho θ pos col.2.1 ![p.1,p.2.1,k]
    intro j
    fin_cases j
    · exact col.2.2.1
    · exact col.2.2.2
    · exact eq
  obtain ⟨lo,hi⟩ := h.2 _ col
  refine ⟨lt_of_le_of_ne lo (fun e => miss _ e.symm),lt_of_le_of_ne hi ?_⟩
  intro e
  apply miss (p.2.2+1)
  simpa using e

theorem wall_at {u v : ℤ} (ho : HollowImage b) (hi : Interior b u v) :
    ∃ k, Wall b (u,v,k) := by
  obtain ⟨θ,pos,h⟩ := hi
  obtain ⟨k,hk⟩ := column_band ho pos h
  exact ⟨k,⟨θ,pos,h⟩,hk⟩

theorem xy (b : Fin 3 → Row (Fin m)) (x y c : ℤ) (i : Fin m) :
    ((adjust x y c).rows b 0 i,(adjust x y c).rows b 1 i) = (b 0 i,b 1 i) := by
  simp [Move.rows,Move.apply,adjust,Fin.sum_univ_succ]

theorem column_adjust {u v : ℤ} {θ : Fin m → ℝ} (x y c : ℤ) :
    Column ((adjust x y c).rows b) u v θ ↔ Column b u v θ := by
  simp only [Column,Move.rows,Move.apply,adjust,Fin.sum_univ_succ]
  simp

theorem Wall.shear {u v k : ℤ} (h : Wall b (u,v,k)) (x y c : ℤ) :
    Wall ((adjust x y c).rows b) (u,v,k+c-x*u-y*v) := by
  obtain ⟨⟨θ,pos,col⟩,wall⟩ := h
  refine ⟨⟨θ,pos,(column_adjust x y c).mpr col⟩,fun μ hm => ?_⟩
  have H := (column_adjust x y c).mp hm
  have e : height ((adjust x y c).rows b) μ =
      height b μ + c - (x:ℝ)*u - (y:ℝ)*v := by
    simp [height,Move.rows,Move.apply,adjust,Fin.sum_univ_succ,mul_add,sum_add_distrib,
      mul_neg,mul_left_comm (μ _) (x:ℝ),mul_left_comm (μ _) (y:ℝ),← sum_mul,
      ← mul_sum,H.2.1,H.2.2.1,H.2.2.2]
    ring
  have h := wall μ H
  simp only [e]
  push_cast
  constructor <;> linarith only [h.1,h.2]

assert_kernel_only Wall.strict
assert_kernel_only Wall.shear
end Zakharov.Slice.Spatial.Grid
