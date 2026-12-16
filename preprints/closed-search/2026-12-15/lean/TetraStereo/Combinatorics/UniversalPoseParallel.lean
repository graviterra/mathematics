import TetraStereo.Combinatorics.UniversalPoseBasic

/-! # Pooling carrier directions when all the axes are parallel

The carrier signs stay attached to their own axis, even for opposite
axis directions. Only the orthogonality constraint transfers.
-/
namespace TetraStereo.Combinatorics.Universal.Pose
open HexagonStrip Twist
open scoped InnerProductSpace

variable {P : Type} {a : P → V} {r : P → Fin 4 → V} {t : ℝ}

theorem ray_iff (x m : V) (t : ℝ) :
    (0 < ⟪m,x⟫_ℝ ∧ t * ‖x‖^2 ≤ ⟪m,x⟫_ℝ^2) ↔
    x ≠ 0 ∧ 0 < ⟪m,unit x⟫_ℝ ∧ t ≤ ⟪m,unit x⟫_ℝ^2 := by
  by_cases h : x = 0
  · simp [h]
  have p := norm_pos_iff.mpr h
  rw [unit,real_inner_smul_right,← div_eq_inv_mul,div_pow,
    div_pos_iff_of_pos_right p,le_div_iff₀ (sq_pos_of_pos p)]
  simp only [h,ne_eq,not_false_eq_true,true_and]

theorem fits_iff (v : V) (x : Fin 4 → V) (t : ℝ) (m : V) :
    Fits v x t m ↔ v ≠ 0 ∧ (∀ i, x i ≠ 0) ∧ At v (fun i => unit (x i)) t m := by
  have hn : ‖m‖^2 = 1 ↔ ‖m‖ = 1 := by
    constructor
    · intro h; nlinarith [norm_nonneg m]
    rintro h; simp [h]
  simp only [Fits,At,ray_iff,forall_and,hn]
  tauto

theorem orth_parallel {x y m : V} (hx : x ≠ 0) (h : cp x y = 0)
    (e : ⟪x,m⟫_ℝ = 0) : ⟪y,m⟫_ℝ = 0 := by
  obtain ⟨k,rfl⟩ := Hinge.parallel_of_normal_zero hx h
  rw [real_inner_smul_left,e,mul_zero]

theorem orth_pool {p : P} (nz : ∀ i, a i ≠ 0)
    (par : ∀ i, cp (a p) (a i) = 0)
    (orth : ∀ i j, ⟪a i,r i j⟫_ℝ = 0) (i : P) (j : Fin 4) :
    ⟪a p,r i j⟫_ℝ = 0 := by
  apply orth_parallel (nz i) _ (orth i j)
  have e : cp (a i) (a p) = -cp (a p) (a i) := by
    ext k; fin_cases k <;> simp [cp] <;> ring
  rw [e,par,neg_zero]

theorem parallel_iff {p : P} (par : ∀ i, cp (a p) (a i) = 0) :
    Common a r t ↔ (∀ i, a i ≠ 0) ∧
      Good (a p) (fun k : P × Fin 4 => r k.1 k.2) t := by
  constructor
  · rintro ⟨m,h⟩
    have f (i) := (fits_iff ..).mp (h i)
    exact ⟨fun i => (f i).1,(f p).1,fun k => (f k.1).2.1 k.2,
      m,(f p).2.2.1,(f p).2.2.2.1,fun k => (f k.1).2.2.2.2 k.2⟩
  rintro ⟨nz,hx,n,m,o,w,h⟩
  exact ⟨m,fun i => (fits_iff ..).mpr ⟨nz i,fun j => n (i,j),
    orth_parallel hx (par i) o,w,fun j => h (i,j)⟩⟩

assert_kernel_only ray_iff
assert_kernel_only fits_iff
assert_kernel_only orth_parallel
assert_kernel_only orth_pool
assert_kernel_only parallel_iff
end TetraStereo.Combinatorics.Universal.Pose
