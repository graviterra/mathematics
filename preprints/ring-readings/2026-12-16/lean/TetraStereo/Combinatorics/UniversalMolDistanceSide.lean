import TetraStereo.Combinatorics.UniversalMolDistanceSeparate
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # From interval measurements to restrictions on all affine dependences

Only signs compatible with the chosen partition need testing. On an
exact Euclidean table this is equivalent to exclusion of the corresponding
signed affine dependence. On intervals it holds simultaneously in every
realization, with zero weights free to take either sign.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Five
open Universal
variable {I : Type} [Fintype I] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {lo hi : I → I → ℝ} {c : I → Bool}

def StrictSide (lo hi : I → I → ℝ) (c : I → Bool) : Prop :=
  ∀ w : I → ℝ, ∑ i, w i = 0 → w ≠ 0 →
    (∀ i, if c i then 0 ≤ w i else w i ≤ 0) → 0 < Flip.form (Flip.cut lo hi c) w

theorem strictSide_of_pd (h : Flip.PD (Flip.cut lo hi c)) : StrictSide lo hi c :=
  fun w bal nz _ => h w bal nz

theorem StrictSide.compl (h : StrictSide lo hi c) : StrictSide lo hi (fun i => !(c i)) := by
  intro w bal nz sign
  have e := h (-w) (by simp [Finset.sum_neg_distrib,bal]) (neg_ne_zero.mpr nz) (by
    intro i
    specialize sign i
    cases eq : c i <;> simp [eq] at sign ⊢ <;> assumption)
  rw [Flip.cut_compl]
  simpa [Flip.form] using e

theorem StrictSide.indep (h : StrictSide lo hi c) (p : I → V)
    (box : Flip.Box lo hi (fun i j => ‖p i - p j‖^2))
    (w : I → ℝ) (bal : ∑ i, w i = 0) (nz : w ≠ 0)
    (sign : ∀ i, if c i then 0 ≤ w i else w i ≤ 0) :
    ∑ i, w i • p i ≠ 0 := by
  have pos := (h w bal nz sign).trans_le (cut_le_norm p box c w bal sign)
  intro bad
  simp [bad] at pos

theorem strictSide_exact (p : I → V) (c : I → Bool) :
    StrictSide (fun i j => ‖p i-p j‖^2) (fun i j => ‖p i-p j‖^2) c ↔
      ∀ w : I → ℝ, ∑ i, w i = 0 → w ≠ 0 →
        (∀ i, if c i then 0 ≤ w i else w i ≤ 0) → ∑ i, w i • p i ≠ 0 := by
  refine ⟨fun h => h.indep p (fun _ _ => ⟨le_rfl,le_rfl⟩),?_⟩
  intro h w bal nz sign
  have eq : Flip.cut (fun i j => ‖p i-p j‖^2) (fun i j => ‖p i-p j‖^2) c =
      (fun i j => ‖p i-p j‖^2) := by funext i j; simp [Flip.cut]
  rw [eq,Flip.form_sq_dist p w bal]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (h w bal nz sign)))

variable [DecidableEq I]

noncomputable def sides (lo hi : I → I → ℝ) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter fun s : Finset I => StrictSide lo hi (fun i => decide (i ∈ s))

theorem mem_sides (s : Finset I) :
    s ∈ sides lo hi ↔ StrictSide lo hi (fun i => decide (i ∈ s)) := by
  classical
  simp [sides]

theorem sides_closed (s : Finset I) (h : s ∈ sides lo hi) : sᶜ ∈ sides lo hi := by
  rw [mem_sides] at h ⊢
  simpa using h.compl

omit [DecidableEq I] in
private theorem extend_sum {W : Type*} [AddCommMonoid W] (s : Finset I) (w : s → W)
    (g : I → W) (inside : ∀ i : s, g i = w i) (outside : ∀ i ∉ s, g i = 0) :
    ∑ i, g i = ∑ i, w i := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ h => outside i h),
      ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ => inside i

/-- A panel on which every labelling extends to a certified split must be
affinely independent in *each* realization of the intervals. -/
theorem shattered_independent (p : I → V) (box : Flip.Box lo hi (fun i j => ‖p i - p j‖^2))
    (s : Finset I) (h : (sides lo hi).Shatters s) :
    AffineIndependent ℝ (fun i : s => p i) := by
  rw [affineIndependent_iff_of_fintype]
  intro w bal z i
  rw [Finset.weightedVSub_eq_linear_combination _ bal] at z
  let g (j : I) := if a : j ∈ s then w ⟨j,a⟩ else 0
  have ins (j : s) : g j = w j := by simp [g,j.property]
  have out (j : I) (a : j ∉ s) : g j = 0 := dif_neg a
  have bg : ∑ j, g j = 0 := (extend_sum s w g ins out).trans bal
  have zg : ∑ j, g j • p j = 0 := (extend_sum s (fun j => w j • p j)
    (fun j => g j • p j) (fun j => by simp only [ins]) (fun j a => by simp only [out j a,zero_smul])).trans z
  obtain ⟨t,ht,eq⟩ := h (Finset.filter_subset (fun j => 0 < g j) s)
  by_contra ne
  have nz : g ≠ 0 := fun e => ne ((ins i).symm.trans (congrFun e i))
  apply ((mem_sides t).mp ht).indep p box g bg nz _ zg
  intro j
  by_cases a : j ∈ s
  · have iff : j ∈ t ↔ 0 < g j := by
      have key : j ∈ s ∩ t ↔ j ∈ s.filter (fun i => 0 < g i) := by rw [eq]
      simpa [a] using key
    simp only [decide_eq_true_eq,iff]
    split
    · exact le_of_lt ‹_›
    exact le_of_not_gt ‹_›
  simp [out j a]

theorem shattered_bound [FiniteDimensional ℝ V] (p : I → V)
    (box : Flip.Box lo hi (fun i j => ‖p i - p j‖^2))
    (s : Finset I) (h : (sides lo hi).Shatters s) :
    s.card ≤ Module.finrank ℝ V + 1 := by
  have b := (shattered_independent p box s h).card_le_finrank_succ
  rw [Fintype.card_coe] at b
  exact b.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)

assert_kernel_only StrictSide.compl
assert_kernel_only StrictSide.indep
assert_kernel_only strictSide_exact
assert_kernel_only shattered_independent
assert_kernel_only shattered_bound
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Five
