import TetraStereo.Combinatorics.UniversalMolJointCountPose

/-!
# Splitting a pose count at a two-valued squared distance

The pinned observation is a coordinate of the complete proper-motion
invariant. Distinct values therefore divide whole proper-motion classes.
A branch can be empty or infinite, and no independence of different
observations is required.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open HexagonStrip

variable {n : ℕ} (cs : List (Constraint (Fin n))) (i j : Fin n) (r s : ℚ)

def pin := Constraint.dot i j i (.exactly r) :: cs

theorem pin_iff (p : Fin n → V) :
    Realizes (pin cs i j r) p ↔ Realizes cs p ∧ ‖p i - p j‖^2 = (r : ℝ) := by
  simp only [pin,Realizes,List.forall_mem_cons,Constraint.Holds,
    Band.exactly_iff,real_inner_self_eq_norm_sq]
  tauto

theorem image_pin_iff (v : Feature n → ℝ) :
    v ∈ image (pin cs i j r) ↔ v ∈ image cs ∧ v (.inl (i,j)) = (r : ℝ) := by
  rw [image_iff,image_iff]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨fit,eq⟩ := (pin_iff cs i j r p).mp hp
    exact ⟨⟨p,fit,rfl⟩,eq⟩
  rintro ⟨⟨p,hp,rfl⟩,eq⟩
  exact ⟨p,(pin_iff cs i j r p).mpr ⟨hp,eq⟩,rfl⟩

theorem count_pin (h : ∀ p, Realizes cs p → ‖p i-p j‖^2 = (r : ℝ)) :
    count cs = count (pin cs i j r) := by
  have eq : image cs = image (pin cs i j r) := by
    ext v
    rw [image_pin_iff]
    refine ⟨fun hv => ⟨hv,?_⟩,And.left⟩
    obtain ⟨p,hp,rfl⟩ := (image_iff cs v).mp hv
    exact h p hp
  apply Option.ext
  intro a
  rw [count_some_iff,count_some_iff,eq]

theorem disjoint_pin (hne : r ≠ s) :
    Disjoint (image (pin cs i j r)) (image (pin cs i j s)) := by
  refine Set.disjoint_left.mpr fun v hr hs => ?_
  have e := ((image_pin_iff cs i j r v).mp hr).2.symm.trans
    ((image_pin_iff cs i j s v).mp hs).2
  exact hne (by exact_mod_cast e)

theorem image_fork (h : ∀ p, Realizes cs p →
    ‖p i-p j‖^2 = (r : ℝ) ∨ ‖p i-p j‖^2 = (s : ℝ)) :
    image cs = image (pin cs i j r) ∪ image (pin cs i j s) := by
  ext v
  rw [Set.mem_union,image_pin_iff,image_pin_iff,← and_or_left]
  refine ⟨fun hv => ⟨hv,?_⟩,And.left⟩
  obtain ⟨p,hp,rfl⟩ := (image_iff cs v).mp hv
  exact h p hp

/-- Either infinite branch makes the whole family infinite. -/
def sumCounts : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a+b)
  | none, _ => none
  | some _, none => none

theorem count_fork_all (hne : r ≠ s) (h : ∀ p, Realizes cs p →
    ‖p i-p j‖^2 = (r : ℝ) ∨ ‖p i-p j‖^2 = (s : ℝ)) :
    count cs = sumCounts (count (pin cs i j r)) (count (pin cs i j s)) := by
  have eq := image_fork cs i j r s h
  cases ha : count (pin cs i j r) with
  | none =>
    rw [sumCounts,count_none_iff,← finite_iff,eq,Set.finite_union]
    exact fun hf => (count_none_iff _ |>.mp ha) ((finite_iff _).mp hf.1)
  | some a =>
    cases hb : count (pin cs i j s) with
    | none =>
      rw [sumCounts,count_none_iff,← finite_iff,eq,Set.finite_union]
      exact fun hf => (count_none_iff _ |>.mp hb) ((finite_iff _).mp hf.2)
    | some b =>
      obtain ⟨fa,ea⟩ := (count_some_iff _ _).mp ha
      obtain ⟨fb,eb⟩ := (count_some_iff _ _).mp hb
      rw [sumCounts,count_some_iff,eq,Set.ncard_union_eq (disjoint_pin cs i j r s hne) fa fb,
        ea,eb]
      exact ⟨fa.union fb,rfl⟩

theorem count_fork (hne : r ≠ s) (h : ∀ p, Realizes cs p →
    ‖p i-p j‖^2 = (r : ℝ) ∨ ‖p i-p j‖^2 = (s : ℝ))
    (a b : ℕ) (ha : count (pin cs i j r) = some a) (hb : count (pin cs i j s) = some b) :
    count cs = some (a+b) := by
  rw [count_fork_all cs i j r s hne h,ha,hb,sumCounts]

assert_kernel_only pin_iff
assert_kernel_only image_pin_iff
assert_kernel_only count_pin
assert_kernel_only disjoint_pin
assert_kernel_only image_fork
assert_kernel_only count_fork_all
assert_kernel_only count_fork
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
