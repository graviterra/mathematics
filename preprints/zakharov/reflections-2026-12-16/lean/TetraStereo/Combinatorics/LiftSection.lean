import TetraStereo.Combinatorics.LiftSectionRead

/-! # A simultaneous linear section respecting prescribed supports

The local tests for individual omitted vertices can be satisfied at once.
A separate dual reading per vertex defines a projection along their span.
Its kernel contains every old column, so it descends to the quotient.
-/
namespace Zakharov.Lattice
open Finset Submodule Module
open scoped Classical
variable {K V ι κ : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι] {X : ι → V} {Z : κ → V} {F : κ → Finset ι} {d : ℕ}

/-- A section of the quotient map whose correction to each marked column
is a linear combination of the old columns in the prescribed support. -/
def SupportedSection (K : Type) [Field K] [Module K V]
    (X : ι → V) (Z : κ → V) (F : κ → Finset ι) : Prop :=
  let W := span K (Set.range X)
  ∃ (T : V ⧸ W →ₗ[K] V) (c : κ → ι → K),
    (∀ s, W.mkQ (T s) = s) ∧
    (∀ q i, i ∉ F q → c q i = 0) ∧
    (∀ q, T (W.mkQ (Z q)) = Z q + ∑ i, c q i • X i)

theorem simultaneous_section [FiniteDimensional K V] (ind : LinearIndependent K X)
    (dim : finrank K V ≤ Fintype.card ι + d) (h : LocalRead K d X Z F) :
    SupportedSection K X Z F := by
  choose f diag zero off using h.dual ind dim
  let W := span K (Set.range X)
  let P : V →ₗ[K] V := LinearMap.id - ∑ i, (f i).smulRight (X i)
  have eq (x : V) : P x = x - ∑ i, f i x • X i := by
    simp only [P,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.sum_apply,LinearMap.smulRight_apply]
  have vanish : W ≤ LinearMap.ker P := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change P (X i) = 0
    rw [eq,sum_eq_single i,diag,one_smul,sub_self]
    · exact fun j _ ne => by rw [zero j i ne.symm,zero_smul]
    · exact fun bad => (bad (mem_univ i)).elim
  have kill (i) : W.mkQ (X i) = 0 := by
    rw [← LinearMap.mem_ker,W.ker_mkQ]
    exact subset_span (Set.mem_range_self i)
  refine ⟨W.liftQ P vanish,fun q i => -f i (Z q),?_,?_,?_⟩
  · intro s
    obtain ⟨x,rfl⟩ := W.mkQ_surjective s
    change W.mkQ (P x) = _
    rw [eq,map_sub,map_sum]
    simp only [map_smul,kill,smul_zero,sum_const_zero,sub_zero]
  · intro q i hi
    exact neg_eq_zero.mpr (off i q hi)
  · intro q
    change P (Z q) = _
    simp only [eq,neg_smul,sum_neg_distrib,sub_eq_add_neg]

assert_kernel_only simultaneous_section
#print axioms Zakharov.Lattice.simultaneous_section
end Zakharov.Lattice
