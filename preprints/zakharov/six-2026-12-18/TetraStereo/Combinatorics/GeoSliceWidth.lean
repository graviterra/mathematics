import TetraStereo.Combinatorics.GeoSliceNorm
import TetraStereo.Combinatorics.GeoSliceSweep
import TetraStereo.Combinatorics.GeoSliceTriangle
import TetraStereo.Combinatorics.GeoMid

/-!
# All five middle-section shapes suffice in width two

The first two types allow direct arguments. For each compact remaining
type a horizontal shear puts the outer layers in a region certified by
the exhaustive list of integral coordinate changes.
-/
namespace Zakharov.Slice
open Family Finset
variable {n : ℕ} {b : Fin 3 → Row (Fin n)}

def shear (u v : ℤ) : Move :=
  ⟨![![1,0,u],![0,1,v],![0,0,1]],![-u,-v,0],![![1,0,-u],![0,1,-v],![0,0,1]]⟩

theorem shear_ok (u v : ℤ) : (shear u v).ok := by
  simp only [Move.ok,Bool.and_eq_true,decide_eq_true_eq]
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [shear,Fin.sum_univ_succ]

theorem compact_shape (hf : Full b)
    (range : ∀ i, 0 ≤ b 2 i ∧ b 2 i ≤ 2)
    (bot : ∃ i, b 2 i = 0) (top : ∃ i, b 2 i = 2)
    (t : ℤ) (ht : t = 0 ∨ t = 1 ∨ t = 2)
    (hs : ∀ i j, b 2 i + b 2 j = 2 → shape t (b 0 i + b 0 j) (b 1 i + b 1 j)) :
    solved b := by
  obtain ⟨u,v,e,k,l,pars,reg⟩ := normalize (b 0) (b 1) (b 2) t ht range bot top
    (fun i hi => by simpa only [two_mul] using hs i i (by omega))
    (fun i j hi hj => hs i j (by omega))
  apply (shear u v).pull (shear_ok u v)
  apply solve_region ((shear u v).full (shear_ok u v) hf) pars (swept pars)
  intro i
  have ex : (shear u v).rows b 0 i = shift (b 0) (b 2) u i := by
    simp [Move.rows,Move.apply,shear,Fin.sum_univ_succ,shift]
    ring
  have ey : (shear u v).rows b 1 i = shift (b 1) (b 2) v i := by
    simp [Move.rows,Move.apply,shear,Fin.sum_univ_succ,shift]
    ring
  have ez : (shear u v).rows b 2 i = b 2 i := by
    simp [Move.rows,Move.apply,shear,Fin.sum_univ_succ]
  rw [ex,ey,ez]
  exact reg i

inductive Kind where
  | strip
  | triangle
  | compact (t : ℤ) (ht : t = 0 ∨ t = 1 ∨ t = 2)

def accept : Kind → ℤ → ℤ → Prop
  | .strip, x, _ => 0 ≤ x ∧ x ≤ 2
  | .triangle, x, y => 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 4
  | .compact t _, x, y => shape t x y

theorem width_two (hf : Full b)
    (range : ∀ i, 0 ≤ b 2 i ∧ b 2 i ≤ 2)
    {o t} (ho : b 2 o = 0) (ht : b 2 t = 2)
    (k : Kind) (h : ∀ i j, b 2 i + b 2 j = 2 →
      accept k (b 0 i + b 0 j) (b 1 i + b 1 j)) : solved b := by
  cases k with
  | strip =>
    have ne : ∃ i j, b 0 i ≠ b 0 j := by
      by_contra! eq
      have con := (hf (-(b 0 o)) ![1,0,0] (fun i => by
        simp [Fin.sum_univ_succ,eq i o])).2 0
      contradiction
    exact Or.inl (mid_project hf range ho ht ⟨1,0,0,fun i => by simp⟩ ne h)
  | triangle =>
    have e : ![b 0,b 1,b 2] = b := by funext j; fin_cases j <;> rfl
    have p (i j) (hz : b 2 i + b 2 j = 2) :
        0 ≤ b 0 i + b 0 j ∧ 0 ≤ b 1 i + b 1 j ∧ b 0 i + b 0 j + (b 1 i + b 1 j) ≤ 4 :=
      h i j hz
    apply triangle (b:=b) (b 0) (b 1) (b 2) (e.symm ▸ hf : Full ![b 0,b 1,b 2])
      _ _ range ⟨o,ho⟩ ⟨t,ht⟩
    · intro i hi
      have := p i i (by omega)
      omega
    · intro i j hi hj
      have := p i j (by omega)
      omega
    · intro j
      exact ⟨0,fun l => if l = j then 1 else 0,fun i => by simp [ite_mul]; fin_cases j <;> rfl⟩
    · intro j
      refine ⟨1,0,one_ne_zero,fun l => if l = j then 1 else 0,fun i _ => ?_⟩
      simp [ite_mul]
      fin_cases j <;> rfl
  | compact u hu => exact compact_shape hf range ⟨o,ho⟩ ⟨t,ht⟩ u hu h

assert_kernel_only compact_shape
assert_kernel_only width_two
end Zakharov.Slice
