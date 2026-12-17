import TetraStereo.Combinatorics.WideEdges

/-!
# A nine-point configuration in three dimensions

Put one label at each corner of the doubled triangle, at height zero,
and two labels with heights ±1 over each midpoint. A comparison must
stay on one side. There both the sum and the difference of the side
coordinate and the height take only the two values 0 and 2.
-/
namespace Zakharov
namespace Nine
open Family.Plane Edel

def x : Row (Fin 9) := ![0,2,0,1,1,0,0,1,1]
def y : Row (Fin 9) := ![0,0,2,0,0,1,1,1,1]
def z : Row (Fin 9) := ![0,0,0,1,-1,1,-1,1,-1]

def side (r : Row (Fin 9)) (i : Fin 9) :=
  (r i + z i = 0 ∨ r i + z i = 2) ∧ (r i + -1 * z i = 0 ∨ r i + -1 * z i = 2)

instance (r : Row (Fin 9)) (i : Fin 9) : Decidable (side r i) := by
  unfold side
  infer_instance

private theorem cases9 : ∀ i : Fin 9,
    (y i = 0 → side x i) ∧ (x i = 0 → side y i) ∧ (x i + y i = 2 → side x i) := by
  decide +kernel

private theorem inj9 : ∀ i j : Fin 9, x i = x j → y i = y j → z i = z j → i = j := by
  decide +kernel

private theorem image : Triangle x y := by
  unfold Triangle
  decide +kernel

private theorem isolate {w : Comparison (Fin 9)} {r : Row (Fin 9)}
    (hr : w.agrees r) (hz : w.agrees z) (h : ∀ j, side r (w.left j)) :
    Fixed w r ∧ Fixed w z := by
  have A := two (hr.plus hz) 0 2 fun j => (h j).1
  have B := two (hr.plus (hz.scale (-1))) 0 2 fun j => (h j).2
  constructor <;> intro i j <;> have ha := A i j <;> have hb := B i j <;> dsimp at ha hb <;> omega

def points (i : Fin 9) : Fin 3 → ℤ := ![x i,y i,z i]

theorem nine : UnitConfig points := by
  intro w hw
  have hx : w.agrees x := hw 0
  have hy : w.agrees y := hw 1
  have hz : w.agrees z := hw 2
  obtain ⟨i,j,hij⟩ := w.mixed
  apply hij
  rcases edge image hx hy with h|h|h
  · obtain ⟨u,v⟩ := isolate hx hz fun j => (cases9 _).1 (h j)
    exact inj9 _ _ (u i j) ((h i).trans (h j).symm) (v i j)
  · obtain ⟨u,v⟩ := isolate hy hz fun j => (cases9 _).2.1 (h j)
    exact inj9 _ _ ((h i).trans (h j).symm) (u i j) (v i j)
  · obtain ⟨u,v⟩ := isolate hx hz fun j => (cases9 _).2.2 (h j)
    exact inj9 _ _ (u i j) (by have := h i; have := h j; have := u i j; omega) (v i j)

assert_kernel_only nine
end Nine

theorem nine_le : 9 ≤ L 3 :=
  le_csSup (lBounded 3) (show 9 ∈ lSizes 3 from ⟨Nine.points,Nine.nine⟩)

assert_kernel_only nine_le
end Zakharov
