import TetraStereo.Combinatorics.ShortLoss

/-!
# Extending an exceptional subfamily to a basis

An independent family that loses rank modulo p lies in a full rational
row basis with the same failure. In full dimension the exceptional prime
therefore divides the nonzero determinant of a lattice simplex.
-/

namespace Zakharov.Short
open ShortDet

variable {ι : Type} [Fintype ι] {d m p : ℕ}

/-- Complete independent labelled rows to a basis of the entire row space. -/
theorem extend_rows {κ K : Type} [Fintype κ] [Field K]
    (A : Matrix ι κ K) (f : Fin m ↪ ι) (hi : LinearIndependent K (A.row ∘ f)) :
    ∃ g : Fin A.rank ↪ ι, Set.range f ⊆ Set.range g ∧ LinearIndependent K (A.row ∘ g) := by
  classical
  have hs := (linearIndepOn_range_iff f.injective A.row).mpr hi
  obtain ⟨b,_,hfb,hcover,hb⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  rw [Set.image_univ] at hcover
  have hspan : Submodule.span K (A.row '' b) = Submodule.span K (Set.range A.row) :=
    le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr hcover)
  have hc : A.rank = Fintype.card b := by
    rw [A.rank_eq_finrank_span_row, ← hspan, Set.image_eq_range]
    exact finrank_span_eq_card hb
  let e : Fin A.rank ≃ b := Fintype.equivOfCardEq ((Fintype.card_fin _).trans hc)
  let g : Fin A.rank ↪ ι := ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective⟩
  refine ⟨g,?_,hb.comp e e.injective⟩
  intro i hi
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hfb hi⟩
  exact ⟨j,congrArg Subtype.val hj⟩

variable [Fact p.Prime]

/-- The enlarged family remains dependent modulo p because it contains f. -/
theorem loss_basis (X : Configuration ι d) (f : Fin m ↪ ι)
    (hq : LinearIndependent ℚ ((base (fun i j => (X i j : ℚ))).row ∘ f))
    (hp : ¬ LinearIndependent (ZMod p) ((base (reduce p X)).row ∘ f)) :
    ∃ g : Fin (base (fun i j => (X i j : ℚ))).rank ↪ ι, Set.range f ⊆ Set.range g ∧
      LinearIndependent ℚ ((base (fun i j => (X i j : ℚ))).row ∘ g) ∧
      ¬ LinearIndependent (ZMod p) ((base (reduce p X)).row ∘ g) := by
  obtain ⟨g,hfg,hg⟩ := extend_rows (base (fun i j => (X i j : ℚ))) f hq
  refine ⟨g,hfg,hg,fun h => hp ?_⟩
  exact (linearIndepOn_range_iff f.injective _).mp
    (((linearIndepOn_range_iff g.injective _).mpr h).mono hfg)

/-- When the configuration spans, the witness extends to a simplex using
all d+1 homogeneous coordinates in some order. -/
theorem loss_simplex (X : Configuration ι d) (f : Fin m ↪ ι)
    (hq : LinearIndependent ℚ ((base (fun i j => (X i j : ℚ))).row ∘ f))
    (hp : ¬ LinearIndependent (ZMod p) ((base (reduce p X)).row ∘ f))
    (hfull : (base (fun i j => (X i j : ℚ))).rank = d+1) :
    ∃ g : Fin (d+1) ↪ ι, Set.range f ⊆ Set.range g ∧
      ∃ c : Fin (d+1) ≃ Option (Fin d), ((integerBase X).submatrix g c).det ≠ 0 ∧
        (p : ℤ) ∣ ((integerBase X).submatrix g c).det := by
  have h := loss_basis X f hq hp
  rw [hfull] at h
  obtain ⟨g,hfg,hq',hp'⟩ := h
  obtain ⟨⟨c,hc⟩,hd⟩ := loss_minor X g hq' hp'
  have bij := (Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective,by simp⟩
  exact ⟨g,hfg,Equiv.ofBijective c bij,hc,hd c⟩

assert_kernel_only extend_rows
assert_kernel_only loss_basis
assert_kernel_only loss_simplex
#print axioms Zakharov.Short.loss_basis
#print axioms Zakharov.Short.loss_simplex

end Zakharov.Short
