import TetraStereo.Combinatorics.LeapGermRealize

/-! # The minimal subfamily uses specified signed comparisons

Its first row is the negative side of the axial slab at the anchor.
Its remaining rows are slot zero at the anchor and slot one everywhere
else. The ambient domain throughout is the unit sphere.
-/
namespace TetraStereo.Combinatorics.Universal.LeapGerm
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {v : ℚ}

def chosen (n : ℕ) (v : ℚ) (m : V) : Row n → Prop
  | none =>
    let a := bond (pose n v none)
    (-(11/15:ℝ)) * ‖a‖ ≤ ⟪a,m⟫_ℝ
  | some none => Strict (ray (pose n v none) 0) m
  | some (some i) => Strict (ray (pose n v (some i)) 1) m

theorem chosen_iff (v : ℚ) (m : V) (r : Row n) :
    chosen n v m r ↔ row v (scaled m) r := by
  rcases r with _|(_|i)
  · change -(11/15:ℝ)*‖bond anchor‖ ≤ ⟪bond anchor,m⟫_ℝ ↔ 15*m 2 ≤ 11
    rw [anchor_bond,norm_neg,normZ]
    norm_num [carrierZ,Matrix.cons_val_two,PiLp.inner_apply,Fin.sum_univ_succ]
    constructor <;> intro h <;> linarith
  · change Strict (ray anchor 0) m ↔ 10 < (scaled m).x
    rw [anchor_ray,x_iff]
  rw [chosen,grid_ray,if_pos rfl,tilt_iff]
  rfl

theorem chosen_from_full {m : V}
    (ok : ∀ k : Option (Fin n), (reading k).Holds (positions n v) m) (r : Row n) :
    chosen n v m r := by
  rcases r with _|(_|i)
  · have h := ((holds_iff _ _ _).mp (ok none)).2.1
    change Axial (bond anchor) m at h
    rw [anchor_bond,anchor_iff] at h
    exact (chosen_iff v m _).mpr h.2
  · exact ((holds_iff _ _ _).mp (ok none)).2.2 0
  · exact ((holds_iff _ _ _).mp (ok (some i))).2.2 1

theorem minimal_actual (hn : 3 ≤ n) (h : Window n v) :
    Fintype.card (Row n) = n+2 ∧
    (¬ ∃ m : V, ‖m‖^2 = 1 ∧ ∀ r : Row n, chosen n v m r) ∧
    ∀ r : Row n, ∃ m : V, ‖m‖^2 = 1 ∧ ∀ j : Row n, j ≠ r → chosen n v m j := by
  obtain ⟨c,fail,pass⟩ := minimal hn h
  refine ⟨c,?_,fun r => ?_⟩
  · rintro ⟨m,hm,t⟩
    exact fail ⟨scaled m,(unit_iff _).mp hm,fun j => (chosen_iff _ _ _).mp (t j)⟩
  obtain ⟨P,s,ok⟩ := pass r
  refine ⟨direction P,(unit_iff _).mpr (by rw [rescale]; exact s.1),fun j ne => ?_⟩
  rw [chosen_iff,rescale]
  exact ok j ne

assert_kernel_only chosen_from_full
assert_kernel_only minimal_actual
end
end TetraStereo.Combinatorics.Universal.LeapGerm
