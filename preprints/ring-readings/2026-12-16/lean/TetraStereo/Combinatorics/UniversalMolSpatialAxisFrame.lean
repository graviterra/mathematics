import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # An orthogonal frame for a hinge

Three nonzero mutually perpendicular vectors detect equality of points.
No normalizations or square roots are needed to recover a vector in the
perpendicular plane.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open HexagonStrip
open scoped InnerProductSpace

variable {d a b : V}

theorem axis_ext (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (da : ⟪d,a⟫_ℝ = 0) (db : ⟪d,b⟫_ℝ = 0) (ab : ⟪a,b⟫_ℝ = 0)
    {x y : V} (dx : ⟪d,x⟫_ℝ = ⟪d,y⟫_ℝ)
    (ax : ⟪a,x⟫_ℝ = ⟪a,y⟫_ℝ) (bx : ⟪b,x⟫_ℝ = ⟪b,y⟫_ℝ) : x = y := by
  let v : Fin 3 → V := ![d,a,b]
  have ad := (real_inner_comm d a).trans da
  have bd := (real_inner_comm d b).trans db
  have ba := (real_inner_comm a b).trans ab
  have li : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    have dot (z : V) := congrArg (fun u => ⟪z,u⟫_ℝ) hw
    fin_cases i
    · have h := dot d
      simp [Fin.sum_univ_succ,v,inner_add_right,real_inner_smul_right,da,db] at h
      exact h.resolve_right hd
    · have h := dot a
      simp [Fin.sum_univ_succ,v,inner_add_right,real_inner_smul_right,ad,ab] at h
      exact h.resolve_right ha
    · have h := dot b
      simp [Fin.sum_univ_succ,v,inner_add_right,real_inner_smul_right,bd,ba] at h
      exact h.resolve_right hb
  have top := li.span_eq_top_of_card_eq_finrank (by simp [V,finrank_euclideanSpace])
  apply ext_inner_left ℝ
  intro z
  have hz : z ∈ Submodule.span ℝ (Set.range v) := by rw [top]; trivial
  induction hz using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨i,rfl⟩ := hu
    fin_cases i
    · exact dx
    · exact ax
    · exact bx
  | zero => simp
  | add u w _ _ hu hw => rw [inner_add_left,inner_add_left,hu,hw]
  | smul r u _ hu => rw [real_inner_smul_left,real_inner_smul_left,hu]

theorem axis_perp (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (da : ⟪d,a⟫_ℝ = 0) (db : ⟪d,b⟫_ℝ = 0) (ab : ⟪a,b⟫_ℝ = 0)
    {x : V} (dx : ⟪d,x⟫_ℝ = 0) :
    ∃ u v : ℝ, x = u • a + v • b := by
  refine ⟨⟪a,x⟫_ℝ / ⟪a,a⟫_ℝ,⟪b,x⟫_ℝ / ⟪b,b⟫_ℝ,axis_ext hd ha hb da db ab ?_ ?_ ?_⟩
  · simp [inner_add_right,real_inner_smul_right,da,db,dx]
  · simp only [inner_add_right,real_inner_smul_right,ab,mul_zero,add_zero]
    exact (div_mul_cancel₀ _ (real_inner_self_pos.mpr ha).ne').symm
  · simp only [inner_add_right,real_inner_smul_right,(real_inner_comm a b).trans ab,
      mul_zero,zero_add]
    exact (div_mul_cancel₀ _ (real_inner_self_pos.mpr hb).ne').symm

assert_kernel_only axis_ext
assert_kernel_only axis_perp
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
