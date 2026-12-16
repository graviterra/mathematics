import TetraStereo.Combinatorics.UniversalPoseRelaxRead

/-! # Two affine plane boundaries on the unit sphere

The cross product fixes the direction of their intersection line.
Its closest point to the origin is perpendicular to this direction.
Keep both candidate slots even at tangencies, on dependent inputs,
or if the line misses the sphere. The caller checks the constraints
on the resulting candidates.
-/
namespace TetraStereo.Combinatorics.Universal.Patch
open HexagonStrip
open scoped InnerProductSpace

noncomputable def hits (a b : V) (h k : ℝ) : List V :=
  let c := cp a b
  let D := ‖c‖^2
  let q := D⁻¹ • (h • cp b c + k • cp c a)
  let t := Real.sqrt ((1-‖q‖^2)/D)
  [q + t • c, q - t • c]

theorem hits_length (a b : V) (h k : ℝ) : (hits a b h k).length = 2 := rfl

private theorem numerator (a b c : V) (h k : ℝ) :
    h • cp b c + k • cp c a = cp c (k • a - h • b) := by
  ext i
  fin_cases i <;> simp [cp] <;> ring

private theorem resolve (a b : V) (h k : ℝ) (m : V) (ne : cp a b ≠ 0)
    (e : ⟪a,m⟫_ℝ = h) (f : ⟪b,m⟫_ℝ = k) :
    let c := cp a b
    let D := ‖c‖^2
    let q := D⁻¹ • (h • cp b c + k • cp c a)
    ⟪q,c⟫_ℝ = 0 ∧ ∃ s : ℝ, m = q + s • c := by
  dsimp only
  rw [numerator]
  constructor
  · rw [real_inner_smul_left,Hinge.normal_left,mul_zero]
  have u : k • a - h • b = cp m (cp a b) := by
    rw [triple_cp,real_inner_comm b m,real_inner_comm a m,e,f]
  have nz : ‖cp a b‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ne)
  refine ⟨(‖cp a b‖^2)⁻¹ * ⟪cp a b,m⟫_ℝ,?_⟩
  rw [u,triple_cp,real_inner_self_eq_norm_sq,smul_sub,inv_smul_smul₀ nz,
    smul_smul,sub_add_cancel]

private theorem sphere_line (q c m : V) (ne : c ≠ 0) (hm : ‖m‖^2 = 1)
    (orth : ⟪q,c⟫_ℝ = 0) (line : ∃ s : ℝ, m = q + s • c) :
    let t := Real.sqrt ((1-‖q‖^2)/‖c‖^2)
    m ∈ [q + t • c, q - t • c] := by
  obtain ⟨s,hs⟩ := line
  rw [hs,norm_add_sq_real,real_inner_smul_right,orth,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs] at hm
  have e : (1-‖q‖^2)/‖c‖^2 = s^2 := by
    rw [div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))]
    linarith only [hm]
  dsimp only
  rw [e,Real.sqrt_sq_eq_abs]
  rcases le_total 0 s with pos|neg
  · rw [abs_of_nonneg pos]
    exact List.mem_cons.mpr (Or.inl hs)
  rw [abs_of_nonpos neg,neg_smul,sub_neg_eq_add]
  exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr hs))

theorem hits_mem (a b : V) (h k : ℝ) (m : V) (ne : cp a b ≠ 0)
    (hm : ‖m‖^2 = 1) (e : ⟪a,m⟫_ℝ = h) (f : ⟪b,m⟫_ℝ = k) :
    m ∈ hits a b h k := by
  obtain ⟨orth,line⟩ := resolve a b h k m ne e f
  exact sphere_line _ _ _ ne hm orth line

assert_kernel_only hits_length
assert_kernel_only hits_mem
end TetraStereo.Combinatorics.Universal.Patch
