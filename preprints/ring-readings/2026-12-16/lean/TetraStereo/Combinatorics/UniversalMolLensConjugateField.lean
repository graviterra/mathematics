import TetraStereo.Combinatorics.UniversalMolOrbitRadicalFlip

/-!
# A common field for all two-valued squared distances

Subtracting a known center does not change the generated field. Over any
base field of measured values the resulting extension is multiquadratic.
An arbitrary field expression is fixed under every real embedding over
the measurements exactly when it belongs to the base field.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens

open OrbitRadical

variable {I : Type} (D : I → I → ℝ)

noncomputable def tableField : Subfield ℝ :=
  Subfield.closure (Set.range fun z : I × I => D z.1 z.2)

theorem tableField_mem (i j : I) : D i j ∈ tableField D :=
  Subfield.subset_closure ⟨(i,j),rfl⟩

theorem tableField_le (K : Subfield ℝ) : tableField D ≤ K ↔ ∀ i j, D i j ∈ K := by
  refine ⟨fun h i j => h (tableField_mem D i j),fun h => Subfield.closure_le.mpr ?_⟩
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact h i j

theorem shifted_field (K : Subfield ℝ) (c : I → I → ℝ) (hc : ∀ i j, c i j ∈ K) :
    K ⊔ tableField D =
    (extension K (fun z : I × I => D z.1 z.2 - c z.1 z.2)).toSubfield := by
  let r := fun z : I × I => D z.1 z.2 - c z.1 z.2
  have le := base_le K r
  apply le_antisymm
  · refine sup_le le ((tableField_le D _).mpr fun i j => ?_)
    have m : D i j - c i j ∈ (extension K r).toSubfield := (gen K r (i,j)).property
    exact sub_add_cancel (D i j) (c i j) ▸
      (extension K r).toSubfield.add_mem m (le (hc i j))
  rw [as_closure]
  refine Subfield.closure_le.mpr ?_
  rintro x (hx|⟨⟨i,j⟩,rfl⟩)
  · exact (le_sup_left : K ≤ K ⊔ tableField D) hx
  exact (K ⊔ tableField D).sub_mem
    ((le_sup_right : tableField D ≤ K ⊔ tableField D) (tableField_mem D i j))
    ((le_sup_left : K ≤ K ⊔ tableField D) (hc i j))

def Over (K : Subfield ℝ) {L : Subfield ℝ} (φ : L →+* ℝ) : Prop :=
  ∀ x : L, (x : ℝ) ∈ K → φ x = (x : ℝ)

private theorem radical_fixed {α : Type} [Finite α] (K : Subfield ℝ) (r : α → ℝ)
    (sq : ∀ i, r i ^ 2 ∈ K) (x : (extension K r).toSubfield) :
    (x : ℝ) ∈ K ↔ ∀ φ : (extension K r).toSubfield →+* ℝ, Over K φ → φ x = (x : ℝ) := by
  refine ⟨fun h φ fix => fix x h,fun h => (fixed_iff K r sq x).mpr ?_⟩
  intro g
  let φ : (extension K r).toSubfield →+* ℝ :=
    (extension K r).toSubfield.subtype.comp g.toAlgHom.toRingHom
  apply Subtype.ext
  apply h φ
  intro y hy
  exact congrArg Subtype.val (g.commutes (⟨y,hy⟩ : K))

theorem relative_fixed [Finite I] (K : Subfield ℝ)
    (quad : ∀ i j, ∃ c ∈ K, (D i j - c)^2 ∈ K) :
    ∀ x : ↥(K ⊔ tableField D),
      (x : ℝ) ∈ K ↔ ∀ φ : ↥(K ⊔ tableField D) →+* ℝ, Over K φ → φ x = (x : ℝ) := by
  choose c hc sq using quad
  rw [shifted_field D K c hc]
  exact radical_fixed K _ (fun z => sq z.1 z.2)

assert_kernel_only tableField_mem
assert_kernel_only tableField_le
assert_kernel_only shifted_field
assert_kernel_only relative_fixed

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens
