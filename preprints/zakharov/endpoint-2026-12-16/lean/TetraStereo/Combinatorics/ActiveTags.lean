import TetraStereo.Combinatorics.CubicThreeNormals

/-! # A sparse functional leaves many undetected normals

In a six-dimensional space, assume any three distinct labels give
independent vectors. A functional supported on at most two remaining
labels removes at most two vectors while lowering the span rank by at
least one. Four steps from eleven labels would retain three vectors
of rank at most two. Thus at least five labels are silent.
-/
namespace Zakharov.Lattice
open Finset Module
open scoped Classical
variable {ι : Type} {S U : Finset ι} {f : ι → Form5} {silent : ι → Prop}

private noncomputable def tagSpan (f : ι → Form5) (U : Finset ι) :=
  Submodule.span ℚ (f '' (U : Set ι))

private theorem tag_mem (f : ι → Form5) {i : ι} (hi : i ∈ U) : f i ∈ tagSpan f U :=
  Submodule.subset_span ⟨i,hi,rfl⟩

private theorem remove_tag
    (detect : ∀ i ∈ S, ¬ silent i → ∃ g : Form5 →ₗ[ℚ] ℚ,
      g (f i) ≠ 0 ∧ (S.filter (fun j => g (f j) ≠ 0)).card ≤ 2)
    (sub : U ⊆ S) (many : (S.filter silent).card < U.card) :
    ∃ V ⊆ S, U.card ≤ V.card + 2 ∧ finrank ℚ (tagSpan f V) < finrank ℚ (tagSpan f U) := by
  have bad : ¬ ∀ i ∈ U, silent i :=
    fun h => many.not_ge (card_le_card fun i hi => mem_filter.mpr ⟨sub hi,h i hi⟩)
  push_neg at bad
  obtain ⟨i,hi,act⟩ := bad
  obtain ⟨g,nz,small⟩ := detect i (sub hi) act
  let V := U.filter (fun j => g (f j) = 0)
  have vu : V ⊆ U := filter_subset _ _
  refine ⟨V,vu.trans sub,?_,?_⟩
  · have low : (U.filter (fun j => g (f j) ≠ 0)).card ≤ 2 := by
      refine (card_le_card ?_).trans small
      intro j hj
      exact mem_filter.mpr ⟨sub (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
    have s := card_filter_add_card_filter_not (s:=U) (fun j => g (f j) = 0)
    exact s.ge.trans (Nat.add_le_add_left low V.card)
  have kill : tagSpan f V ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact LinearMap.mem_ker.mpr (mem_filter.mp (show j ∈ V from hj)).2
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono
    (Set.image_mono (show (V : Set ι) ⊆ (U : Set ι) from vu))) ?_
  exact fun le => nz (LinearMap.mem_ker.mp (kill (le (tag_mem f hi))))

theorem five_silent
    (large : 11 ≤ S.card)
    (triple : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      LinearIndependent ℚ ![f i,f j,f k])
    (detect : ∀ i ∈ S, ¬ silent i → ∃ g : Form5 →ₗ[ℚ] ℚ,
      g (f i) ≠ 0 ∧ (S.filter (fun j => g (f j) ≠ 0)).card ≤ 2) :
    5 ≤ (S.filter silent).card := by
  by_contra! few
  have high : finrank ℚ (tagSpan f S) ≤ 6 := by
    refine (Submodule.finrank_le _).trans ?_
    rw [finrank_fintype_fun_eq_card,Fintype.card_option,Fintype.card_fin]
  obtain ⟨A,sa,ma,ra⟩ := remove_tag detect (Finset.Subset.refl S) (by omega)
  obtain ⟨B,sb,mb,rb⟩ := remove_tag detect sa (by omega)
  obtain ⟨C,sc,mc,rc⟩ := remove_tag detect sb (by omega)
  obtain ⟨D,sd,md,rd⟩ := remove_tag detect sc (by omega)
  obtain ⟨E,ed,three⟩ := exists_subset_card_eq (show 3 ≤ D.card by omega)
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp three
  have hi : i ∈ D := ed (by simp)
  have hj : j ∈ D := ed (by simp)
  have hk : k ∈ D := ed (by simp)
  have low := three_normals_rank (triple i (sd hi) j (sd hj) k (sd hk) ij ik jk)
    (tag_mem f hi) (tag_mem f hj) (tag_mem f hk)
  omega

assert_kernel_only five_silent
#print axioms Zakharov.Lattice.five_silent
end Zakharov.Lattice
