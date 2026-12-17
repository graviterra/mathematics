import TetraStereo.Combinatorics.UniversalMolJointPose
import TetraStereo.Combinatorics.UniversalMolJointPackField
import TetraStereo.Combinatorics.UniversalMolJointMinimum

/-!
# The same probe generates the exact field of each labelled pose

For each feasible pose, the scalar belongs to an intermediate field
exactly when that field admits an unscaled oriented axial word for
that pose. The weights and the polynomial decoders work simultaneously
on every class. The fields themselves may differ between classes.
This statement concerns the invariant field. Cartesian coordinates in
the chosen Euclidean frame may require further square roots.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open Universal Universal.Cell HexagonStrip HexagonCage

variable {n : ℕ} (cs : List (Constraint (Fin n)))

theorem support_finite (finite : FinitePoses cs) :
    {t : ℝ | (support cs).Holds (fun _ => t)}.Finite := by
  refine (((finite_iff cs).mpr finite).image (Sheets.weighted (packet cs).terms)).subset ?_
  intro t ht
  obtain ⟨p,hp,rfl⟩ := (support_iff cs t).mp ht
  exact ⟨_,(image_iff cs _).mpr ⟨p,hp,rfl⟩,(probe_weighted cs p).symm⟩

theorem support_root (finite : FinitePoses cs) {t : ℝ}
    (ht : (support cs).Holds (fun _ => t)) : t ∈ realRoots (cutCoeffs (support cs)) := by
  apply (mem_realRoots _ _).mpr
  refine ⟨(cutPolynomial_spec (support cs)).1,(cutPolynomial_aeval (support cs) _).mpr ?_⟩
  have eq (x : ℝ) (_ : x ∈ Set.univ) :
      (support cs).Holds (fun _ => x) ↔
        (support cs).Holds (Function.update (fun _ => 0) () x) := by
    rw [show Function.update (fun _ : Unit => (0:ℝ)) () x = (fun _ => x) by
      funext u; cases u; simp]
  exact Energy.countable_slice_subset () _ (support_finite cs finite).countable
    isOpen_univ (support cs) eq ⟨ht,Set.mem_univ _⟩

theorem probe_algebraic (finite : FinitePoses cs) {p : Fin n → V} (hp : Realizes cs p) :
    IsAlgebraic ℚ (probe cs p) :=
  ⟨_,(mem_realRoots _ _).mp (support_root cs finite
    ((support_iff cs _).mpr ⟨p,hp,rfl⟩))⟩

private theorem weighted_mem {J : Type} (F : IntermediateField ℚ ℝ)
    (v : J → ℝ) (h : ∀ j, v j ∈ F) (terms : List (J × ℕ)) :
    Sheets.weighted terms v ∈ F := by
  unfold Sheets.weighted
  induction terms with
  | nil => exact F.zero_mem
  | cons a rest ih =>
    rw [List.map_cons,List.sum_cons]
    exact F.add_mem (F.mul_mem (F.natCast_mem _) (h _)) ih

theorem probe_mem (finite : FinitePoses cs) {p : Fin n → V} (hp : Realizes cs p)
    (F : IntermediateField ℚ ℝ) :
    probe cs p ∈ F ↔ ∀ j, values p j ∈ F := by
  constructor
  · intro ht j
    rw [← recover cs finite hp j]
    exact expr_mem F ht _
  intro h
  rw [probe_weighted]
  exact weighted_mem F _ h _

theorem generates (finite : FinitePoses cs) {p : Fin n → V} (hp : Realizes cs p) :
    Moment.Generates p (probe cs p) := by
  intro F
  rw [probe_mem cs finite hp,Moment.Carries,Axis.written_iff]
  constructor
  · intro h
    exact ⟨fun i j => h (.inl (i,j)),fun o i j k => h (.inr ((o,i),j,k))⟩
  rintro ⟨d,v⟩ (⟨i,j⟩|⟨⟨o,i⟩,j,k⟩)
  · exact d i j
  exact v o i j k

assert_kernel_only support_finite
assert_kernel_only support_root
assert_kernel_only probe_algebraic
assert_kernel_only probe_mem
assert_kernel_only generates

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
