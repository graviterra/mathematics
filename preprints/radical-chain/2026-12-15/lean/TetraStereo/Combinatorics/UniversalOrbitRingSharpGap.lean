import TetraStereo.Combinatorics.UniversalOrbitRingSharpLength

/-! # Exact minimum gap and the rigidity of equality

In a three-edge path, projecting the outer two edges on the middle
bond gives disjoint intervals. The positive angular margin makes the
gap strictly larger away from either endpoint of the middle bond.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {a b c d : Address n} {x y : V}

def DoubleEnds (n : ℕ) (x y : V) :=
  ∃ a b : Address n, bond a b = 2 ∧ x = point a ∧ y = point b

theorem arm_support (ab : bond a b ≠ 0) (ac : bond a c ≠ 0) (bc : b ≠ c)
    (hx : x ∈ segment ℝ (point a) (point b)) :
    0 ≤ ⟪x - point a,point a - point c⟫_ℝ ∧
      (⟪x - point a,point a - point c⟫_ℝ = 0 → x = point a) := by
  rw [segment_eq_image] at hx
  obtain ⟨t,⟨lo,_⟩,rfl⟩ := hx
  have e : (1-t) • point a + t • point b - point a =
      t • (point b - point a) := by module
  rw [e,real_inner_smul_left]
  have p : 0 < ⟪point b - point a,point a - point c⟫_ℝ :=
    lt_of_lt_of_le (by norm_num) (obtuse ab ac bc)
  refine ⟨mul_nonneg lo p.le,fun eq => ?_⟩
  rw [(mul_eq_zero.mp eq).resolve_right p.ne']
  simp

private theorem expansion (x y p q : V) :
    dist x y^2 = dist p q^2 + ‖(x-p)-(y-q)‖^2 +
      2 * ⟪x-p,p-q⟫_ℝ + 2 * ⟪y-q,q-p⟫_ℝ := by
  have e : x-y = ((x-p)-(y-q))+(p-q) := by abel
  rw [dist_eq_norm,dist_eq_norm,e,norm_add_sq_real,inner_sub_left,
    show q-p = -(p-q) by abel,inner_neg_right]
  ring

theorem span_bound (ab : bond a b ≠ 0) (cd : bond c d ≠ 0) (ac : bond a c ≠ 0)
    (bc : b ≠ c) (da : d ≠ a) (hx : x ∈ segment ℝ (point a) (point b))
    (hy : y ∈ segment ℝ (point c) (point d)) :
    minimumSq ≤ dist x y^2 ∧ (dist x y^2 = minimumSq → DoubleEnds n x y) := by
  have ca : bond c a ≠ 0 := by rw [comm]; exact ac
  obtain ⟨u,u'⟩ := arm_support ab ac bc hx
  obtain ⟨v,v'⟩ := arm_support cd ca da hy
  obtain ⟨length,exactLength⟩ := carbon_sq (center_carbon ab ac bc) (center_carbon cd ca da) ac
  have e := expansion x y (point a) (point c)
  have h := sq_nonneg ‖(x-point a)-(y-point c)‖
  constructor
  · linarith only [e,h,u,v,length]
  intro eq
  exact ⟨a,c,exactLength (by linarith only [e,h,u,v,length,eq]),
    u' (by linarith only [e,h,u,v,length,eq]),v' (by linarith only [e,h,u,v,length,eq])⟩

theorem sharp_gap (ab : bond a b ≠ 0) (cd : bond c d ≠ 0)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (hx : x ∈ segment ℝ (point a) (point b)) (hy : y ∈ segment ℝ (point c) (point d)) :
    minimumSq ≤ dist x y^2 ∧ (dist x y^2 = minimumSq → DoubleEnds n x y) := by
  have ba : bond b a ≠ 0 := by rw [comm]; exact ab
  have dc : bond d c ≠ 0 := by rw [comm]; exact cd
  have hx' : x ∈ segment ℝ (point b) (point a) := by rw [segment_symm]; exact hx
  have hy' : y ∈ segment ℝ (point d) (point c) := by rw [segment_symm]; exact hy
  by_cases p : bond a c = 0
  · by_cases q : bond b c = 0
    · by_cases r : bond a d = 0
      · by_cases s : bond b d = 0
        · have gt := lt_of_lt_of_le (show minimumSq < 2 by norm_num [minimumSq])
            (remote_bonds ab cd ac ad bc bd p q r s hx hy)
          exact ⟨gt.le,fun e => (gt.ne' e).elim⟩
        exact span_bound ba dc s ad bc.symm hx' hy'
      exact span_bound ab dc r bd ac.symm hx hy'
    exact span_bound ba cd q ac bd.symm hx' hy
  exact span_bound ab cd p bc ad.symm hx hy

assert_kernel_only arm_support
assert_kernel_only span_bound
assert_kernel_only sharp_gap
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
