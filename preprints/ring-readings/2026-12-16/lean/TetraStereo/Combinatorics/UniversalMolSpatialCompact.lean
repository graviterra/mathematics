import TetraStereo.Combinatorics.UniversalMolSpatialAxis

/-! # A bounded parameter for every axial registration

Opposite reciprocal parameters yield proportional normals. The bounded
interval includes both copies of its endpoint reflection. Deleting the
right endpoint retains the full set of transformations.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open HexagonStrip
open scoped InnerProductSpace

theorem pencil_reciprocal (a b : V) (t : ℝ) (nz : t ≠ 0) :
    pencil a b (-1/t) = (-1/t^2) • pencil a b t := by
  have first : 1 - (-1/t)^2 = (-1/t^2) * (1-t^2) := by field_simp; ring
  have second : -1/t = (-1/t^2) * t := by field_simp
  rw [pencil,pencil,smul_add,smul_smul,smul_smul,first,← second]

theorem shrink_half (a b : V) (t : ℝ) :
    ∃ s, s ∈ Set.Ico (-1:ℝ) 1 ∧ ∀ x, refl (pencil a b t) x = refl (pencil a b s) x := by
  by_cases inside : t ∈ Set.Ico (-1:ℝ) 1
  · exact ⟨t,inside,fun _ => rfl⟩
  have outer : t < -1 ∨ 1 ≤ t := by
    rw [Set.mem_Ico] at inside
    grind
  have nz : t ≠ 0 := by rcases outer with h|h <;> linarith
  refine ⟨-1/t,?_,fun x => ?_⟩
  · rcases outer with h|h
    · have neg : t < 0 := by linarith
      exact ⟨(le_div_iff_of_neg neg).mpr (by linarith),(div_lt_iff_of_neg neg).mpr (by linarith)⟩
    have pos : 0 < t := by linarith
    exact ⟨(le_div_iff₀ pos).mpr (by linarith),(div_lt_iff₀ pos).mpr (by linarith)⟩
  rw [pencil_reciprocal a b t nz,refl_scale _ _ _ (div_ne_zero (by norm_num) (pow_ne_zero _ nz))]

theorem shrink (a b : V) (t : ℝ) :
    ∃ s, s ∈ Set.Icc (-1:ℝ) 1 ∧ ∀ x, refl (pencil a b t) x = refl (pencil a b s) x := by
  obtain ⟨s,h,e⟩ := shrink_half a b t
  exact ⟨s,⟨h.1,h.2.le⟩,e⟩

variable {d a b : V}

theorem axis_half (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (da : ⟪d,a⟫_ℝ = 0) (db : ⟪d,b⟫_ℝ = 0) (ab : ⟪a,b⟫_ℝ = 0)
    (F : V → V) (iso : ∀ x y, ⟪F x,F y⟫_ℝ = ⟪x,y⟫_ℝ) (fix : F d = d) :
    ∃ t : ℝ, t ∈ Set.Ico (-1:ℝ) 1 ∧ ∃ bit : Bool,
      ∀ x, F x = refl (pencil a b t) (if bit then refl a x else x) := by
  obtain ⟨t,bit,h⟩ := axis_complete hd ha hb da db ab F iso fix
  obtain ⟨s,mem,eq⟩ := shrink_half a b t
  exact ⟨s,mem,bit,fun x => (h x).trans (eq _)⟩

theorem axis_bounded (hd : d ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (da : ⟪d,a⟫_ℝ = 0) (db : ⟪d,b⟫_ℝ = 0) (ab : ⟪a,b⟫_ℝ = 0)
    (F : V → V) (iso : ∀ x y, ⟪F x,F y⟫_ℝ = ⟪x,y⟫_ℝ) (fix : F d = d) :
    ∃ t : ℝ, t ∈ Set.Icc (-1:ℝ) 1 ∧ ∃ bit : Bool,
      ∀ x, F x = refl (pencil a b t) (if bit then refl a x else x) := by
  obtain ⟨t,h,c⟩ := axis_half hd ha hb da db ab F iso fix
  exact ⟨t,⟨h.1,h.2.le⟩,c⟩

assert_kernel_only pencil_reciprocal
assert_kernel_only shrink_half
assert_kernel_only shrink
assert_kernel_only axis_half
assert_kernel_only axis_bounded

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
