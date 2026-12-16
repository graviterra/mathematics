import TetraStereo.Combinatorics.UniversalPoseCap

/-! # Rational frames and rational orientation witnesses

All coordinates are given before normalization. The grid parameter,
tilt, frame and orientation are obtained using rational operations alone.
-/
namespace TetraStereo.Combinatorics.Universal.Pose.Grid
open HexagonStrip

def IsRatVec (v : V) : Prop := ∀ j, ∃ q : ℚ, v j = (q : ℝ)

private theorem rational_triple (x y z : ℚ) : IsRatVec !₂[(x:ℝ),(y:ℝ),(z:ℝ)] := by
  intro j
  fin_cases j
  · exact ⟨x,rfl⟩
  · exact ⟨y,rfl⟩
  exact ⟨z,rfl⟩

theorem rat_node (n i : ℕ) : ∃ q : ℚ, node n i = (q : ℝ) := by
  refine ⟨-(i:ℚ)*(1/(2*(n:ℚ))),?_⟩
  simp [node,D]

theorem rat_X (n i : ℕ) : ∃ q : ℚ, X (node n i) = (q : ℝ) := by
  obtain ⟨p,h⟩ := rat_node n i
  refine ⟨(2*(1-p^2)-2*p)/(1+p^2),?_⟩
  simp [X,h]

theorem rat_Y (n i : ℕ) : ∃ q : ℚ, Y (node n i) = (q : ℝ) := by
  obtain ⟨p,h⟩ := rat_node n i
  refine ⟨((1-p^2)+4*p)/(1+p^2),?_⟩
  simp [Y,h]

theorem rat_tilt (n : ℕ) : ∃ q : ℚ, tilt n = (q : ℝ) := by
  let cut : ℚ := 1-(1/(2*(n:ℚ)))^2
  refine ⟨(5*cut^2-4)/(4*cut),?_⟩
  simp [tilt,w,D,cut]

theorem rat_axis (n i : ℕ) : IsRatVec (axis (node n i) (tilt n)) := by
  obtain ⟨x,hx⟩ := rat_X n i
  obtain ⟨y,hy⟩ := rat_Y n i
  obtain ⟨v,hv⟩ := rat_tilt n
  simpa [axis,hx,hy,hv] using rational_triple x y (-v)

theorem rat_ray (n i : ℕ) : IsRatVec (ray (node n i) (tilt n)) := by
  obtain ⟨x,hx⟩ := rat_X n i
  obtain ⟨y,hy⟩ := rat_Y n i
  obtain ⟨v,hv⟩ := rat_tilt n
  simpa [ray,hx,hy,hv] using rational_triple (v*x) (v*y) 5

theorem rat_vec (n i : ℕ) : IsRatVec (vec (X (node n i)) (Y (node n i)) 2) := by
  obtain ⟨x,hx⟩ := rat_X n i
  obtain ⟨y,hy⟩ := rat_Y n i
  simpa [vec,hx,hy] using rational_triple (x/3) (y/3) (2/3)

theorem rat_baseAxis : IsRatVec baseAxis := by
  simpa [baseAxis] using rational_triple 0 0 (-1)

theorem rat_baseRay : IsRatVec baseRay := by
  simpa [baseRay] using rational_triple 1 0 0

theorem rat_pole : IsRatVec (vec 0 0 3) := by
  simpa [vec] using rational_triple 0 0 (3/3)

assert_kernel_only rat_X
assert_kernel_only rat_Y
assert_kernel_only rat_tilt
assert_kernel_only rat_axis
assert_kernel_only rat_ray
assert_kernel_only rat_vec
assert_kernel_only rat_baseAxis
assert_kernel_only rat_baseRay
assert_kernel_only rat_pole
end TetraStereo.Combinatorics.Universal.Pose.Grid
