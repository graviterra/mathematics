import TetraStereo.KernelOnly
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Affine dimension under restriction

We count the constant row. Restricting a configuration to a family of labels
can only lower this dimension, and lowers it strictly if any previously
independent affine rows become dependent. The label map may repeat sites.
-/

namespace Zakharov.ShortDimension

variable {ι J I K : Type*} [Field K] {d : ℕ}

/-- Evaluate an affine function on all labelled points. -/
def ev (X : ι → Fin d → K) : (K × (Fin d → K)) →ₗ[K] (ι → K) :=
  { toFun := fun a i => a.1 + ∑ k, a.2 k * X i k
    map_add' := by
      intro a b
      funext i
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      exact add_add_add_comm _ _ _ _
    map_smul' := by
      intro a b
      funext i
      simp [mul_add, Finset.mul_sum, mul_assoc] }

/-- Dimension of affine functions on the configuration, including constants. -/
noncomputable def dim (X : ι → Fin d → K) : ℕ :=
  Module.finrank K (LinearMap.range (ev X))

theorem dim_le (X : ι → Fin d → K) : dim X ≤ d + 1 := by
  simpa [dim, Module.finrank_fintype_fun_eq_card, Nat.add_comm] using (ev X).finrank_range_le

/-- A coordinate separating a pair allows arbitrary affine interpolation on it. -/
theorem two_le [Nontrivial ι] (X : ι → Fin d → K) (hinj : Function.Injective X) :
    2 ≤ dim X := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (hinj.ne hij)
  let q : LinearMap.range (ev X) →ₗ[K] K × K :=
    { toFun := fun y => (y.val i, y.val j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hq : Function.Surjective q := by
    rintro ⟨a,b⟩
    let u := (a - b) / (X i k - X j k)
    let p : K × (Fin d → K) := (b - u * X j k, Pi.single k u)
    have hu : u * X i k - u * X j k = a - b := by
      rw [← mul_sub]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr hk)
    have he (v : ι) : ev X p v = b - u * X j k + u * X v k := by
      simp [ev, p, Pi.single_apply, ite_mul]
    refine ⟨⟨ev X p, ⟨p,rfl⟩⟩, ?_⟩
    change (ev X p i, ev X p j) = (a,b)
    rw [he, he, sub_add_cancel, sub_add_eq_add_sub, add_sub_assoc, hu, add_sub_cancel]
  have hr : LinearMap.range q = ⊤ := LinearMap.range_eq_top.mpr hq
  have h := q.finrank_range_le
  rw [hr] at h
  simpa [dim] using h

private theorem row_lift (A : Matrix I ι ℤ) (X : ι → Fin d → K)
    (hA : LinearIndependent K (A.map (Int.castRingHom K)).row)
    (hf : ∀ j, ∃ c : K, ∃ u : Fin d → K,
      ∀ i, (A j i : K) = c + ∑ k, u k * X i k) :
    ∃ v : I → LinearMap.range (ev X), LinearIndependent K v ∧
      (LinearMap.range (ev X)).subtype ∘ v = (A.map (Int.castRingHom K)).row := by
  have hm (j : I) : (A.map (Int.castRingHom K)).row j ∈ LinearMap.range (ev X) := by
    obtain ⟨c,u,h⟩ := hf j
    exact ⟨(c,u), funext fun i => (h i).symm⟩
  exact ⟨fun j => ⟨_,hm j⟩, LinearIndependent.of_comp (LinearMap.range (ev X)).subtype hA, rfl⟩

/-- The total number of independent affine rows cannot exceed the dimension. -/
theorem row_count [Fintype I] (A : Matrix I ι ℤ) (X : ι → Fin d → K)
    (hA : LinearIndependent K (A.map (Int.castRingHom K)).row)
    (hf : ∀ j, ∃ c : K, ∃ u : Fin d → K,
      ∀ i, (A j i : K) = c + ∑ k, u k * X i k) :
    Fintype.card I ≤ dim X := by
  obtain ⟨v,hv,_⟩ := row_lift A X hA hf
  exact hv.fintype_card_le_finrank

/-- Dependence on restriction forces a nonzero kernel in the affine function space. -/
theorem drop (A : Matrix I ι ℤ) (X : ι → Fin d → K) (f : J → ι)
    (hA : LinearIndependent K (A.map (Int.castRingHom K)).row)
    (hf : ∀ j, ∃ c : K, ∃ u : Fin d → K,
      ∀ i, (A j i : K) = c + ∑ k, u k * X i k)
    (hd : ¬ LinearIndependent K ((A.map (Int.castRingHom K)).submatrix id f).row) :
    dim (X ∘ f) < dim X := by
  obtain ⟨v,hv,he⟩ := row_lift A X hA hf
  let R := (LinearMap.funLeft K K f).comp (LinearMap.range (ev X)).subtype
  have hr : LinearMap.range R = LinearMap.range (ev (X ∘ f)) := by
    ext y
    constructor
    · rintro ⟨⟨z,⟨a,rfl⟩⟩,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨⟨ev X a,⟨a,rfl⟩⟩,rfl⟩
  have hk : LinearMap.ker R ≠ ⊥ := by
    intro h
    have hv' : LinearIndependent K
        ((LinearMap.funLeft K K f) ∘ ((LinearMap.range (ev X)).subtype ∘ v)) :=
      hv.map' R h
    rw [he] at hv'
    exact hd hv'
  have hp : 0 < Module.finrank K (LinearMap.ker R) := Submodule.one_le_finrank_iff.mpr hk
  unfold dim
  rw [← hr]
  exact (Nat.lt_add_of_pos_right hp).trans_eq R.finrank_range_add_finrank_ker

assert_kernel_only dim_le
assert_kernel_only two_le
assert_kernel_only row_count
assert_kernel_only drop
#print axioms Zakharov.ShortDimension.dim_le
#print axioms Zakharov.ShortDimension.two_le
#print axioms Zakharov.ShortDimension.row_count
#print axioms Zakharov.ShortDimension.drop

end Zakharov.ShortDimension
