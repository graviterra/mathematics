import TetraStereo.Combinatorics.GeoSliceWidth
import TetraStereo.Combinatorics.GeoTallMove

/-!
# A planar and a higher-width input for the solid classification

The planar hypothesis concerns arbitrary arrays in the half lattice.
Coordinates are doubled. A move fixing height acts on a sum of two
points at complementary heights by adding its translation twice.
-/
namespace Zakharov.Slice
open Family Finset Ten
variable {n : ℕ} {b : Fin 3 → Row (Fin n)}

def Move.twice (M : Move) (x y : ℤ) (l : Fin 3) :=
  M.apply ![x,y,2] l + M.t l

def HalfClassification :=
  ∀ {m : ℕ} (p : Fin 2 → Row (Fin m)), Full p → HalfHollow p →
    ∃ M : Move, M.ok ∧ (∀ q, M.apply q 2 = q 2) ∧ ∃ k : Kind,
      ∀ i, accept k (M.twice (p 0 i) (p 1 i) 0) (M.twice (p 0 i) (p 1 i) 1)

theorem Move.pair_sum (M : Move) (i j : Fin n) (hz : b 2 i + b 2 j = 2)
    (l : Fin 3) : M.rows b l i + M.rows b l j =
      M.twice (b 0 i + b 0 j) (b 1 i + b 1 j) l := by
  simp [rows,twice,apply,Fin.sum_univ_succ]
  linear_combination M.a l 2 * hz

theorem normalized (plane : HalfClassification) (hf : Full b) (ho : HollowImage b)
    (range : ∀ i, 0 ≤ b 2 i ∧ b 2 i ≤ 2)
    {i j} (hi : b 2 i = 0) (hj : b 2 j = 2) : solved b := by
  obtain ⟨M,ok,fixZ,k,inside⟩ := plane (middle b) (mid_full hf range hi hj)
    (mid_hollow ho range hi hj)
  have ez (a) : M.rows b 2 a = b 2 a := fixZ (fun l => b l a)
  apply M.pull ok
  apply width_two (M.full ok hf) (fun a => ez a ▸ range a) ((ez i).trans hi)
    ((ez j).trans hj) k
  intro u v hz
  rw [ez,ez] at hz
  obtain ⟨a,ha⟩ := middle_pair hz
  rw [M.pair_sum u v hz,M.pair_sum u v hz]
  have e := inside a
  rw [ha 0,ha 1] at e
  exact e

def ThreeLayers (b : Fin 3 → Row (Fin n)) :=
  ∃ M : Move, M.ok ∧ (∀ i, 0 ≤ M.rows b 2 i ∧ M.rows b 2 i ≤ 2) ∧
    ∃ i j, M.rows b 2 i = 0 ∧ M.rows b 2 j = 2

def Narrow (b : Fin 3 → Row (Fin n)) :=
  ∃ M : Move, M.ok ∧ ∀ i, 0 ≤ M.rows b 0 i ∧ M.rows b 0 i ≤ 1

theorem layer_solved (plane : HalfClassification) (hf : Full b) (ho : HollowImage b)
    (h : Narrow b ∨ ThreeLayers b) : solved b := by
  rcases h with ⟨M,ok,small⟩|⟨M,ok,range,i,j,hi,hj⟩
  · exact M.pull ok (direct (M.full ok hf) (Or.inl small))
  · exact M.pull ok (normalized plane (M.full ok hf) (M.hollow ok ho) range hi hj)

def WideClassification :=
  ∀ {m : ℕ} (a : Fin 3 → Row (Fin m)), Full a → HollowImage a →
    8 < (univ.image (fun i l => a l i)).card → ¬ Narrow a → ¬ ThreeLayers a → solved a

theorem classification (plane : HalfClassification) (wide : WideClassification) :
    SolidClassification := by
  intro m a hf ho count
  by_cases h : Narrow a ∨ ThreeLayers a
  · exact layer_solved plane hf ho h
  · exact wide a hf ho count (fun e => h (.inl e)) (fun e => h (.inr e))

assert_kernel_only normalized
assert_kernel_only layer_solved
assert_kernel_only classification
end Zakharov.Slice
