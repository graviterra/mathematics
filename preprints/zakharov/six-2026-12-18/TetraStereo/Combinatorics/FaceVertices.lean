import TetraStereo.Combinatorics.FaceLattice

/-! A version naming the vertex condition and the lattice point
condition separately. This rules out redundant labels and repetitions. -/
namespace Zakharov.Geometric
open Finset
variable {n d : ℕ} {X : Points n d}

def Vertices (X : Points n d) : Prop :=
  ∀ i k, OnFace X (X i) k → i = k

def HollowPolytope (X : Points n d) : Prop :=
  Vertices X ∧ ∀ q, LatticePoint X q → ∃ i, X i = q

theorem self_face (X : Points n d) (i : Fin n) : OnFace X (X i) i :=
  onFace_iff.mpr ⟨1,fun _ => i,fun j => by simp,0,rfl⟩

theorem Vertices.injective (h : Vertices X) : Function.Injective X := by
  intro i k eq
  exact h i k (by rw [eq]; exact self_face X k)

theorem hollow_iff : Hollow X ↔ HollowPolytope X := by
  constructor
  · intro h
    constructor
    · intro i k hk
      let P : LatticePoint X (X i) :=
        ⟨Fin 1,fun _ => i,fun _ => self_face X i,fun _ => 1,by simp,fun _ => by simp⟩
      exact h _ P _ _ (self_face X i) hk
    · intro q P
      have ex : Nonempty P.terms := by
        by_contra! emp
        have one := P.one
        simp at one
      obtain ⟨t⟩ := ex
      refine ⟨P.site t,?_⟩
      have same (s) : P.site s = P.site t := h q P _ _ (P.localSite s) (P.localSite t)
      funext j
      rw [← P.value j]
      calc
        X (P.site t) j = (↑(∑ s, P.coeff s) : ℚ) * X (P.site t) j := by rw [P.one];simp
        _ = _ := by
          rw [Int.cast_sum,sum_mul]
          exact sum_congr rfl fun s _ => by rw [same s]
  · rintro ⟨v,only⟩ q P i k hi hk
    obtain ⟨a,eq⟩ := only q P
    subst q
    exact (v a i hi).symm.trans (v a k hk)

theorem polytope_sizes (d : ℕ) :
    {n | ∃ X : Points n d, HollowPolytope X} = lSizes d := by
  rw [← vertex_sizes]
  ext
  simp only [Set.mem_setOf_eq,hollow_iff]

noncomputable def polytopeMax (d : ℕ) : ℕ :=
  sSup {n | ∃ X : Points n d, HollowPolytope X}

theorem polytopeMax_eq (d : ℕ) : polytopeMax d = L d := by
  unfold polytopeMax L
  rw [polytope_sizes]

assert_kernel_only Vertices.injective
assert_kernel_only hollow_iff
assert_kernel_only polytope_sizes
assert_kernel_only polytopeMax_eq
end Zakharov.Geometric
