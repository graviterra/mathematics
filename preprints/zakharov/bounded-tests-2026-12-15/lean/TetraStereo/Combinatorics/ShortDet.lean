import TetraStereo.Combinatorics.ShortRows

/-!
# Affine realizability by small determinant tests

The matrix convention is one row per point. Its transpose has the usual
homogeneous point columns. Adjoining a proposed integer test must preserve
the rank. A nonzero base minor and vanishing augmented minors one size
larger certify this over an arbitrary field, even on a deficient support.
-/

namespace Zakharov.ShortDet
open Matrix Short

variable {ι κ K : Type} [Field K] {d m : ℕ}

/-- Homogeneous point coordinates, indexed by the labels. -/
def base (X : ι → Fin d → K) : Matrix ι (Option (Fin d)) K :=
  Matrix.of fun i j => j.elim 1 (X i)

/-- The extra column records the proposed values, reduced in the field. -/
def aug (X : ι → Fin d → K) (r : ι → ℤ) : Matrix ι (Option (Option (Fin d))) K :=
  Matrix.of fun i j => j.elim (r i : K) ((base X).row i)

/-- Some determinant of order m is nonzero. -/
def hasMinor (A : Matrix ι κ K) (m : ℕ) : Prop :=
  ∃ f : Fin m → ι, Function.Injective f ∧
    ∃ g : Fin m → κ, Function.Injective g ∧ (A.submatrix f g).det ≠ 0

variable [Fintype ι] [Fintype κ]

theorem minor_iff (A : Matrix ι κ K) : hasMinor A m ↔ m ≤ A.rank := by
  classical
  constructor
  · rintro ⟨f,_,g,_,hne⟩
    have hi := ShortMinors.independent_of_minor (A.submatrix f id) g hne
    have h := Matrix.rank_submatrix_le f (Equiv.refl κ) A
    change (A.submatrix f id).rank ≤ A.rank at h
    rwa [hi.rank_matrix, Fintype.card_fin] at h
  · intro h
    obtain ⟨I,a,ha,hsp,hli⟩ := exists_linearIndependent' K A.row
    letI : Fintype I := Fintype.ofInjective a ha
    rw [A.rank_eq_finrank_span_row, ← hsp, finrank_span_eq_card hli] at h
    let e : Fin m ↪ I := (Fin.castLEEmb h).trans (Fintype.equivFin I).symm.toEmbedding
    let f := a ∘ e
    have hi : LinearIndependent K (A.submatrix f id).row := hli.comp e e.injective
    obtain ⟨g,hg,hne⟩ := ShortMinors.exists_minor _ hi
    exact ⟨f,ha.comp e.injective,g,hg,hne⟩

omit [Fintype ι] in
private theorem span_base (X : ι → Fin d → K) (r : ι → ℤ) :
    affine X r ↔ (fun i => (r i : K)) ∈ Submodule.span K (Set.range (base X).col) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,u,h⟩
    refine ⟨fun j => j.elim c u,?_⟩
    funext i
    simpa [Finset.sum_apply,Fintype.sum_option,base,Matrix.col] using (h i).symm
  · rintro ⟨v,hv⟩
    refine ⟨v none,fun j => v (some j),fun i => ?_⟩
    simpa [Finset.sum_apply,Fintype.sum_option,base,Matrix.col] using congrFun hv.symm i

theorem affine_iff_rank (X : ι → Fin d → K) (r : ι → ℤ) :
    affine X r ↔ (aug X r).rank ≤ (base X).rank := by
  have hle : Submodule.span K (Set.range (base X).col) ≤
      Submodule.span K (Set.range (aug X r).col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨some i,rfl⟩
  rw [span_base,(base X).rank_eq_finrank_span_cols,(aug X r).rank_eq_finrank_span_cols]
  constructor
  · intro h
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨(_|i),rfl⟩
    · exact h
    · exact Submodule.subset_span ⟨i,rfl⟩
  · intro h
    rw [Submodule.eq_of_le_of_finrank_le hle h]
    exact Submodule.subset_span ⟨none,rfl⟩

/-- An order m guard from the point matrix and vanishing tests of order
m+1 from the augmented matrix suffice. Neither test uses new variables. -/
theorem affine_iff_minor (X : ι → Fin d → K) (r : ι → ℤ) :
    affine X r ↔ ∃ m ≤ d+1, hasMinor (base X) m ∧ ¬hasMinor (aug X r) (m+1) := by
  simp only [affine_iff_rank,minor_iff,not_le]
  constructor
  · intro h
    exact ⟨(base X).rank, by simpa using (base X).rank_le_card_width, le_rfl,
      Nat.lt_succ_of_le h⟩
  · rintro ⟨m,_,h₁,h₂⟩
    exact (Nat.le_of_lt_succ h₂).trans h₁

/-- The same nonzero determinant can serve every test on one support. -/
theorem rows_iff_minor {J : Type} (X : ι → Fin d → K) (A : Matrix J ι ℤ) :
    (∀ j, affine X (A.row j)) ↔ ∃ m ≤ d+1, hasMinor (base X) m ∧
      ∀ j, ¬hasMinor (aug X (A.row j)) (m+1) := by
  simp only [affine_iff_rank,minor_iff,not_le]
  constructor
  · intro h
    exact ⟨(base X).rank, by simpa using (base X).rank_le_card_width, le_rfl,
      fun j => Nat.lt_succ_of_le (h j)⟩
  · rintro ⟨m,_,h₁,h₂⟩ j
    exact (Nat.le_of_lt_succ (h₂ j)).trans h₁

/-- The independent sets of the augmented point columns must remain
independent after deleting the test coordinate. Every independent set
there has size at most d+2. Here a family is written as rows. -/
theorem affine_iff (X : ι → Fin d → K) (r : ι → ℤ) :
    affine X r ↔ ∀ m ≤ d+2, ∀ f : Fin m → ι, Function.Injective f →
      LinearIndependent K ((aug X r).row ∘ f) → LinearIndependent K ((base X).row ∘ f) := by
  constructor
  · rintro ⟨c,u,hu⟩ m _ f _ h
    have hf : affine (X ∘ f) (r ∘ f) := ⟨c,u,fun i => hu (f i)⟩
    have hle := (affine_iff_rank _ _).mp hf
    have hi : LinearIndependent K (aug (X ∘ f) (r ∘ f)).row := h
    rw [hi.rank_matrix] at hle
    have he := hle.antisymm (base (X ∘ f)).rank_le_card_height
    rw [Matrix.rank_eq_finrank_span_row] at he
    exact linearIndependent_iff_card_eq_finrank_span.mpr he
  · intro h
    rw [affine_iff_rank, ← minor_iff]
    let m := (aug X r).rank
    have hm : m ≤ d+2 := by simpa using (aug X r).rank_le_card_width
    obtain ⟨f,hf,g,_,hne⟩ := (minor_iff (m := m) (aug X r)).mpr le_rfl
    have hi := ShortMinors.independent_of_minor ((aug X r).submatrix f id) g hne
    have hb : LinearIndependent K ((base X).submatrix f id).row := h m hm f hf hi
    obtain ⟨g',hg',hne'⟩ := ShortMinors.exists_minor _ hb
    exact ⟨f,hf,g',hg',hne'⟩

assert_kernel_only minor_iff
assert_kernel_only affine_iff_rank
assert_kernel_only affine_iff_minor
assert_kernel_only rows_iff_minor
assert_kernel_only affine_iff
#print axioms Zakharov.ShortDet.rows_iff_minor
#print axioms Zakharov.ShortDet.affine_iff

end Zakharov.ShortDet
