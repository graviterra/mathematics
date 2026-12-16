import TetraStereo.Combinatorics.UniversalPoseRelaxRead
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Spherical sections for a finite arrangement of orientation tests

A single affine constraint gives a translated sphere in a two-dimensional
linear subspace. The arguments include tangent planes and empty sections.
-/
namespace TetraStereo.Combinatorics.Universal.Patch
open HexagonStrip
open scoped InnerProductSpace

theorem sphere_connected : IsPreconnected {m : V | ‖m‖ ^ 2 = 1} := by
  have dim : 1 < Module.finrank ℝ V := by simp [V]
  have eq : {m : V | ‖m‖ ^ 2 = 1} = Metric.sphere (0 : V) 1 := by
    ext m
    rw [Set.mem_setOf_eq, Metric.mem_sphere, dist_zero_right,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  rw [eq]
  exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank dim) _ _

theorem circle_connected (a : V) (h : ℝ) (ha : a ≠ 0) :
    IsPreconnected {m : V | ‖m‖ ^ 2 = 1 ∧ ⟪a,m⟫_ℝ = h} := by
  let S := {m : V | ‖m‖ ^ 2 = 1 ∧ ⟪a,m⟫_ℝ = h}
  change IsPreconnected S
  rcases S.eq_empty_or_nonempty with emp | ⟨m, hm, em⟩
  · rw [emp]
    exact isPreconnected_empty
  let K := (Submodule.span ℝ ({a} : Set V))ᗮ
  have dim : Module.finrank ℝ K = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [finrank_span_singleton ha, V]
  let z := (h / ‖a‖ ^ 2) • a
  have az : ⟪a,z⟫_ℝ = h := by
    unfold z
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))]
  have radius (x : V) (e : ⟪a,x⟫_ℝ = h) : ‖x-z‖ = ‖m-z‖ ↔ ‖x‖ ^ 2 = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real,
      norm_sub_sq_real, real_inner_comm z x, real_inner_comm z m]
    unfold z
    rw [real_inner_smul_left, real_inner_smul_left, e, em, hm, add_left_inj, sub_left_inj]
  have eq : S = (fun y : K => (y : V) + z) '' Metric.sphere (0 : K) ‖m-z‖ := by
    ext x
    constructor
    · rintro ⟨hx, e⟩
      have mem : x-z ∈ K := by
        apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        rw [inner_sub_right, e, az, sub_self]
      refine ⟨⟨x-z, mem⟩, ?_, sub_add_cancel x z⟩
      rw [Metric.mem_sphere, dist_zero_right]
      exact (radius x e).mpr hx
    · rintro ⟨y, hy, rfl⟩
      have ay : ⟪a,(y : V)⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
      have e : ⟪a,(y : V) + z⟫_ℝ = h := by rw [inner_add_right, ay, zero_add, az]
      refine ⟨(radius _ e).mp ?_, e⟩
      rw [add_sub_cancel_right]
      rw [Metric.mem_sphere, dist_zero_right] at hy
      exact hy
  rw [eq]
  have d : 1 < Module.finrank ℝ K := by rw [dim]; decide
  exact (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank d) _ _).image _
    (continuous_subtype_val.add continuous_const).continuousOn

/-- Reflection in the plane orthogonal to b preserves the section. The inner
product with b takes opposite values at the original and reflected points. -/
theorem circle_sample (a : V) (h : ℝ) (ha : a ≠ 0) (m : V) (hm : ‖m‖^2 = 1)
    (e : ⟪a,m⟫_ℝ = h) (b : V) (hb : b ≠ 0) (ab : ⟪a,b⟫_ℝ = 0) :
    ∃ x : V, ‖x‖^2 = 1 ∧ ⟪a,x⟫_ℝ = h ∧ ⟪b,x⟫_ℝ = 0 := by
  let y := m - (2 * ⟪b,m⟫_ℝ / ‖b‖^2) • b
  have nz := norm_ne_zero_iff.mpr hb
  have by' : ⟪b,y⟫_ℝ = -⟪b,m⟫_ℝ := by
    unfold y
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 nz)]
    ring
  have ay : ⟪a,y⟫_ℝ = h := by
    unfold y
    rw [inner_sub_right, real_inner_smul_right, ab, mul_zero, sub_zero, e]
  have ny : ‖y‖^2 = 1 := by
    unfold y
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm b m, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hm]
    field_simp
    ring
  have con := circle_connected a h ha
  have cont : Continuous (fun x : V => ⟪b,x⟫_ℝ) := continuous_const.inner continuous_id
  have mid : (0 : ℝ) ∈ (fun x : V => ⟪b,x⟫_ℝ) ''
      {x : V | ‖x‖ ^ 2 = 1 ∧ ⟪a,x⟫_ℝ = h} := by
    rcases le_total ⟪b,m⟫_ℝ 0 with lo | hi
    · exact con.intermediate_value (a := m) (b := y) ⟨hm,e⟩ ⟨ny,ay⟩ cont.continuousOn
        ⟨lo, by change 0 ≤ ⟪b,y⟫_ℝ; rw [by']; exact neg_nonneg.mpr lo⟩
    · exact con.intermediate_value (a := y) (b := m) ⟨ny,ay⟩ ⟨hm,e⟩ cont.continuousOn
        ⟨by change ⟪b,y⟫_ℝ ≤ 0; rw [by']; exact neg_nonpos.mpr hi, hi⟩
  obtain ⟨x, ⟨hx, ex⟩, bx⟩ := mid
  exact ⟨x, hx, ex, bx⟩

assert_kernel_only sphere_connected
assert_kernel_only circle_connected
assert_kernel_only circle_sample
end TetraStereo.Combinatorics.Universal.Patch
