import TetraStereo.Combinatorics.GeoMidSlice
import TetraStereo.Combinatorics.GeoPlaneMiddle

/-!
# A horizontal section cannot straddle a point of the even lattice

For a level with labels on both sides, consider every segment crossing
it. Each intercept is kept in homogeneous coordinates. If two intercepts
straddled an even lattice point, their displacement vectors would generate
the horizontal line. The two occupied outer levels would then give a
strictly positive average at that lattice point.

Choose the lower wall by minimizing the floor of the half-intercept.
Segments with an endpoint on the level are included. Segments lying
entirely on the level satisfy both homogeneous inequalities identically.
-/
namespace Zakharov.Slice
open Family Family.Plane Finset
open scoped Classical
variable {n : ℕ} {x y : Row (Fin n)}

private theorem horizontal (x y : Row (Fin n)) (a c : ℤ) {i j : Fin n}
    (hi : y i ≤ c) (hj : c ≤ y j) :
    Cone x y a c
      ((x i * (y j-c) + x j * (c-y i) - a * (y j-y i) : ℤ) : ℝ) 0 := by
  have le : 0 ≤ (y j : ℝ) - c := sub_nonneg.mpr (by exact_mod_cast hj)
  have ge : 0 ≤ (c : ℝ) - y i := sub_nonneg.mpr (by exact_mod_cast hi)
  have h := ((site x y a c i).scale le).add ((site x y a c j).scale ge)
  rw [show ((y j : ℝ) - c) * ((y i : ℝ) - c) + ((c : ℝ) - y i) * ((y j : ℝ) - c) = 0
    by ring] at h
  convert h using 1
  push_cast
  ring

theorem half_separate (h : HalfHollow ![x,y]) (k a : ℤ)
    (bot : ∃ i, y i < 2*k) (top : ∃ i, 2*k < y i)
    {p r : Fin n} (hp : y p ≤ 2*k) (hr : 2*k ≤ y r)
    (left : x p*(y r-2*k)+x r*(2*k-y p) < 2*a*(y r-y p))
    (i j : Fin n) (hi : y i ≤ 2*k) (hj : 2*k ≤ y j) :
    x i*(y j-2*k)+x j*(2*k-y i) ≤ 2*a*(y j-y i) := by
  by_contra! right
  obtain ⟨u,hu⟩ := bot
  obtain ⟨v,hv⟩ := top
  letI : Nonempty (Fin n) := ⟨u⟩
  have low := horizontal x y (2*a) (2*k) hp hr
  have high := horizontal x y (2*a) (2*k) hi hj
  have hor := low.all_x (by exact_mod_cast sub_neg.mpr left) high
    (by exact_mod_cast sub_pos.mpr right)
  have spread := Cone.full hor (site x y (2*a) (2*k) u)
    (sub_neg.mpr (by exact_mod_cast hu)) (site x y (2*a) (2*k) v)
    (sub_pos.mpr (by exact_mod_cast hv))
  obtain ⟨θ,pos,total,hx,hy⟩ := Cone.positive spread
  refine h θ pos total ![a,k] ?_
  intro t
  fin_cases t
  · simpa using hx
  · simpa using hy

private theorem intercept_bounds (u v : ℤ) (hv : 0 < v) :
    2 * (u / (2*v)) * v ≤ u ∧ u < (2 * (u / (2*v)) + 2) * v := by
  have pos : 0 < 2*v := by omega
  have lower := Int.emod_nonneg u pos.ne'
  have upper := Int.emod_lt_of_pos u pos
  rw [Int.emod_def] at lower upper
  constructor <;> linarith

theorem half_line (h : HalfHollow ![x,y]) (k : ℤ)
    (bot : ∃ i, y i < 2*k) (top : ∃ i, 2*k < y i) :
    ∃ a : ℤ, ∀ i j, y i ≤ 2*k → 2*k ≤ y j →
      2*a*(y j-y i) ≤ x i*(y j-2*k)+x j*(2*k-y i) ∧
      x i*(y j-2*k)+x j*(2*k-y i) ≤ (2*a+2)*(y j-y i) := by
  let S := univ.filter (fun p : Fin n × Fin n =>
    y p.1 ≤ 2*k ∧ 2*k ≤ y p.2 ∧ y p.1 < y p.2)
  have someS : S.Nonempty := by
    obtain ⟨u,hu⟩ := bot
    obtain ⟨v,hv⟩ := top
    exact ⟨(u,v),mem_filter.mpr ⟨mem_univ _,hu.le,hv.le,hu.trans hv⟩⟩
  let value := fun i j => x i*(y j-2*k)+x j*(2*k-y i)
  let wall := fun p : Fin n × Fin n => value p.1 p.2 / (2*(y p.2 - y p.1))
  obtain ⟨⟨p,r⟩,mem,small⟩ := S.exists_min_image wall someS
  have m : y p ≤ 2*k ∧ 2*k ≤ y r ∧ y p < y r := (mem_filter.mp mem).2
  let a := wall (p,r)
  have below : value p r < 2*(a+1)*(y r-y p) := by
    rw [mul_add 2 a,mul_one]
    exact (intercept_bounds _ _ (sub_pos.mpr m.2.2)).2
  refine ⟨a,fun i j hi hj => ⟨?_,?_⟩⟩
  · by_cases e : y i = y j
    · have ei : y i = 2*k := by omega
      have ej : y j = 2*k := by omega
      simp [ei,ej]
    have gt : y i < y j := by omega
    have le : a ≤ wall (i,j) :=
      small (i,j) (mem_filter.mpr ⟨mem_univ _,hi,hj,gt⟩)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by decide : (0:ℤ) ≤ 2))
      (sub_nonneg.mpr gt.le)).trans (intercept_bounds (value i j) _ (sub_pos.mpr gt)).1
  · rw [show 2*a+2 = 2*(a+1) by ring]
    exact half_separate h k (a+1) bot top m.1 m.2.1 below i j hi hj

assert_kernel_only half_separate
assert_kernel_only half_line
end Zakharov.Slice
