import TetraStereo.Combinatorics.UniversalMolJointCountScalar
import TetraStereo.Combinatorics.UniversalMolJointSheetsFold

/-!
# Exact count of jointly attainable observations

Project each observation individually to test finiteness. An infinite
image has a coordinate realizing an entire open interval. Otherwise
count the distinct roots on the common scalar support. Counting each
observation separately and multiplying would lose correlations.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Cell

variable {I J : Type} [DecidableEq I] [DecidableEq J]
    (xs : List I) (f : Formula I) (u : J → Expr I) (js : List J)

/-- One output variable suffices for the finiteness test. -/
def marginal (v : Expr I) : Formula Unit :=
  let g : Formula (Unit ⊕ I) :=
    .and (f.rename Sum.inr) (.eq (.var (.inl ())) (v.rename Sum.inr))
  (project (xs.map Sum.inr) g).rename (fun _ => ())

theorem marginal_iff (v : Expr I) (full : ∀ i, i ∈ xs) (t : ℝ) :
    t ∈ ray (marginal xs f v) ↔ ∃ ρ, f.Holds ρ ∧ t = v.eval ρ := by
  change (marginal xs f v).Holds (fun _ => t) ↔ _
  rw [marginal,Formula.holds_rename,project_iff]
  simp only [Formula.Holds,Formula.holds_rename,Expr.eval_rename,Expr.eval]
  constructor
  · rintro ⟨σ,keep,ok,eq⟩
    rw [keep (.inl ()) (by simp)] at eq
    exact ⟨_,ok,eq⟩
  rintro ⟨ρ,ok,rfl⟩
  refine ⟨Sum.elim (fun _ => v.eval ρ) ρ,?_,ok,rfl⟩
  intro j miss
  cases j with
  | inl => rfl
  | inr i => exact False.elim (miss (List.mem_map_of_mem (full i)))

def finiteScan : Bool :=
  js.all fun j => !Choice.wide (marginal xs f (u j))

omit [DecidableEq J] in
theorem finiteScan_eq (full : ∀ i, i ∈ xs) :
    finiteScan xs f u js = finiteCheck xs f u js := by
  apply Bool.eq_iff_iff.mpr
  rw [finiteScan,finiteCheck,List.all_eq_true,List.all_eq_true]
  simp_rw [Bool.not_eq_true',finite_ray_iff,recognizes_pair xs f _ _ full]
  constructor
  · intro h j mem
    refine ((h j mem).image fun t => (t,(0:ℝ))).subset ?_
    rintro p ⟨ρ,ok,rfl⟩
    exact ⟨_,(marginal_iff xs f _ full _).mpr ⟨ρ,ok,rfl⟩,by simp⟩
  intro h j mem
  refine ((h j mem).image Prod.fst).subset ?_
  intro t ht
  obtain ⟨ρ,ok,rfl⟩ := (marginal_iff xs f _ full _).mp ht
  exact ⟨_,⟨ρ,ok,rfl⟩,rfl⟩

theorem finiteScan_iff (full : ∀ i, i ∈ xs) (all : ∀ j, j ∈ js) :
    finiteScan xs f u js = true ↔ (observations f u).Finite := by
  rw [finiteScan_eq xs f u js full,finiteCheck_iff xs f u js full all]

def imageCount : Option ℕ :=
  if finiteScan xs f u js then scalarCount (support xs f u js) else none

theorem imageCount_some_iff (full : ∀ i, i ∈ xs) (all : ∀ j, j ∈ js) (n : ℕ) :
    imageCount xs f u js = some n ↔ (observations f u).Finite ∧ (observations f u).ncard = n := by
  rw [imageCount]
  split
  · rename_i pass
    have fin := (finiteScan_iff xs f u js full all).mp pass
    have bij := pack_bijection xs f u js full all fin
    have sz : (observations f u).ncard = (ray (support xs f u js)).ncard := by
      rw [← bij.injOn.ncard_image,bij.image_eq]
      rfl
    have sf : (ray (support xs f u js)).Finite := bij.finite_iff_finite.mp fin
    rw [scalarCount_some_iff,sz,and_iff_right sf,and_iff_right fin]
  rename_i fail
  simp [mt (finiteScan_iff xs f u js full all).mpr fail]

theorem imageCount_none_iff (full : ∀ i, i ∈ xs) (all : ∀ j, j ∈ js) :
    imageCount xs f u js = none ↔ (observations f u).Infinite := by
  constructor
  · intro h fin
    have e := (imageCount_some_iff xs f u js full all _).mpr ⟨fin,rfl⟩
    rw [h] at e
    contradiction
  intro big
  simp [imageCount,finiteScan_iff xs f u js full all,show ¬ (observations f u).Finite from big]

theorem imageCount_none_iff_interval (full : ∀ i, i ∈ xs) (all : ∀ j, j ∈ js) :
    imageCount xs f u js = none ↔
      ∃ j : J, ∃ a b : ℝ, a < b ∧ ∀ t ∈ Set.Ioo a b, ∃ ρ, f.Holds ρ ∧ t = (u j).eval ρ := by
  rw [imageCount_none_iff xs f u js full all,Set.Infinite,← finiteScan_iff xs f u js full all]
  simp only [finiteScan,List.all_eq_true,Bool.not_eq_true',not_forall,exists_prop,
    Bool.not_eq_false,Choice.wide_interval,Set.subset_def,marginal_iff xs f _ full]
  simp [all]

assert_kernel_only marginal_iff
assert_kernel_only finiteScan_eq
assert_kernel_only finiteScan_iff
assert_kernel_only imageCount_some_iff
assert_kernel_only imageCount_none_iff
assert_kernel_only imageCount_none_iff_interval

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
