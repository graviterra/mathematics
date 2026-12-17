import TetraStereo.Combinatorics.UniversalMolJointSourceWidth

/-!
# Two forced readings on the planar boundary of a flexible four-cycle

For any continuous reading with fiber diameter at most r, the report
at a small symmetric pair lies between the reports at two specified
planar shapes. The positions of those shapes depend only on r and on
the small pair. No invariance under rigid motions is required.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
open Set

variable {f : Map4 → ℝ} {r s : ℝ}

noncomputable def edge (s : ℝ) := sample (2+s) (2-s)

private theorem slide {u a b c : ℝ} (h : u ∈ uIcc a b) (no : u ∉ uIcc a c) :
    u ∈ uIcc c b := by
  simp only [mem_uIcc] at h no ⊢
  rcases h with ⟨h,k⟩|⟨h,k⟩
  · exact .inl ⟨(lt_of_not_ge fun e => no (.inl ⟨h,e⟩)).le,k⟩
  exact .inr ⟨h,(lt_of_not_ge fun e => no (.inr ⟨e,k⟩)).le⟩

theorem planar {s : ℝ} (a : -2 < s) (b : s < 2) :
    Realizes rows (edge s) ∧ A (edge s) = 2+s ∧ B (edge s) = 2-s :=
  sample_spec (by unfold Feasible; constructor <;> [linarith;constructor <;> linarith])

theorem sandwich (cont : ContinuousOn f (Realizes rows)) (bound : Bounds f r)
    (lo : 0 < s) (hi : s < 2) (wide : r < 2+s) :
    ∃ x : ℝ, 0 < x ∧ x < 2 ∧ r+x < 2+s ∧
      f (sample x x) ∈ uIcc (f (edge s)) (f (edge (-s))) := by
  obtain ⟨x,pos,small⟩ := exists_between
    (lt_min (by linarith : (0:ℝ) < 2-s) (by linarith : (0:ℝ) < 2+s-r))
  obtain ⟨less,gap⟩ := lt_min_iff.mp small
  have a : Feasible x x := ⟨pos,pos,by linarith⟩
  have b : Feasible (4-x) x := ⟨by linarith,pos,by linarith⟩
  have c : Feasible x (4-x) := ⟨pos,by linarith,by linarith⟩
  have h : f (sample x x) ∈ uIcc (f (sample (4-x) x)) (f (sample x (4-x))) := by
    rcases middle (f (sample x x)) (f (sample (4-x) x)) (f (sample x (4-x))) with m|m|m
    · exact m
    · obtain ⟨t,_,p,_⟩ := bridge cont bound a c b m
      linarith only [(abs_le.mp p).1,less,gap]
    obtain ⟨t,_,_,q⟩ := bridge cont bound a b c m
    linarith only [(abs_le.mp q).1,less,gap]
  have next : f (sample x x) ∈ uIcc (f (edge s)) (f (sample x (4-x))) := by
    apply slide h
    intro m
    obtain ⟨t,ht,p,_⟩ := bridge cont bound b
      (show Feasible (2+s) (2-s) from ⟨by linarith,by linarith,by linarith⟩) a m
    linarith only [(abs_le.mp p).2,gap,
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr less.le)]
  refine ⟨x,pos,by linarith,by linarith,?_⟩
  rw [uIcc_comm] at next ⊢
  apply slide next
  intro m
  obtain ⟨t,ht,_,q⟩ := bridge cont bound c
    (show Feasible (2+ -s) (2- -s) from ⟨by linarith,by linarith,by linarith⟩) a m
  linarith only [(abs_le.mp q).2,gap,
    mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr less.le)]

assert_kernel_only planar
assert_kernel_only sandwich

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
