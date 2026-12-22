import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphCriterion
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Oblique compression for generic graph spectra

Freeze all stiffnesses except one. A visible eigenvector normalized
to unit reading solves a linear equation with one unknown load.
Eliminate that load by projection along its direction. The same trick
on a direct sum excludes any prescribed nontrivial eigenvalue ratio.
-/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
variable {p : ι → Stretch} {Ω : Type}
variable {C : ι → Y →L[ℝ] Y}

namespace Generic
variable {d v x y : X} {K : X →ₗ[ℝ] X} {ρ a t : ℝ}

theorem exceptional {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (f : E →ₗ[ℝ] ℝ) (w : E) (hw : f w ≠ 0)
    (R : ℝ → ℝ → Prop)
    (lift : ∀ t a, R t a → ∃ z : E, z ≠ 0 ∧ f z = 0 ∧ A z + t • w = a • z)
    (uniq : ∀ t u a, R t a → R u a → t = u) :
    {t | ∃ a, R t a}.Finite := by
  let P : Module.End ℝ E := A - ((f.comp A).smulRight ((f w)⁻¹ • w))
  have e (t a : ℝ) (h : R t a) : P.HasEigenvalue a := by
    obtain ⟨z,nz,hz,eq⟩ := lift t a h
    have h₁ : f (A z) = -(t * f w) := by
      have k := congrArg f eq
      simp only [map_add,map_smul,smul_eq_mul,hz,mul_zero] at k
      exact eq_neg_of_add_eq_zero_left k
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := z)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,nz⟩
    change A z - f (A z) • ((f w)⁻¹ • w) = a • z
    rw [h₁,smul_smul,neg_mul,mul_inv_cancel_right₀ hw,neg_smul,sub_neg_eq_add,eq]
  have s (a : ℝ) : {t | R t a}.Subsingleton := fun _ ht _ hu => uniq _ _ a ht hu
  apply (P.finite_hasEigenvalue.biUnion (t := fun a => {t | R t a}) (fun a _ => (s a).finite)).subset
  rintro t ⟨a,ha⟩
  exact mem_biUnion (e t a ha) ha

omit [FiniteDimensional ℝ X] in
theorem unique (sym : K.IsSymmetric) {u : ℝ} (hx : ⟪d,x⟫_ℝ = 1) (hy : ⟪d,y⟫_ℝ = 1)
    (ex : K x + t • d = a • x) (ey : K y + u • d = a • y) : t = u := by
  have q := congrArg (fun z => ⟪z,y⟫_ℝ) ex
  have r := congrArg (fun z => ⟪x,z⟫_ℝ) ey
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hy,show ⟪x,d⟫_ℝ = 1 by rw [real_inner_comm,hx],mul_one] at q r
  linarith only [q,r,sym x y]

theorem one (sym : K.IsSymmetric) (hv : ⟪v,d⟫_ℝ ≠ 0) :
    {t : ℝ | ∃ a : ℝ, ∃ x : X, ⟪d,x⟫_ℝ = 1 ∧ ⟪v,x⟫_ℝ = 0 ∧ K x + t • d = a • x}.Finite := by
  refine exceptional K (innerSL ℝ v).toLinearMap d hv
    (fun t a => ∃ x, ⟪d,x⟫_ℝ = 1 ∧ ⟪v,x⟫_ℝ = 0 ∧ K x + t • d = a • x) ?_ ?_
  · rintro t a ⟨x,hx,hv,e⟩
    exact ⟨x,by rintro rfl; simp at hx,hv,e⟩
  · rintro t u a ⟨x,hx,_,ex⟩ ⟨y,hy,_,ey⟩
    exact unique sym hx hy ex ey

theorem two (sym : K.IsSymmetric) (d : X) (hρ : ρ ≠ 0) (hn : ρ ≠ 1) :
    {t : ℝ | ∃ a : ℝ, ∃ x y : X, ⟪d,x⟫_ℝ = 1 ∧ ⟪d,y⟫_ℝ = 1 ∧
      K x + t • d = a • x ∧ K y + t • d = (ρ*a) • y}.Finite := by
  by_cases hd : d = 0
  · simp [hd]
  let A := K.prodMap (ρ⁻¹ • K)
  let f := (innerSL ℝ d).toLinearMap
  let g := f.comp (LinearMap.fst ℝ X X) - f.comp (LinearMap.snd ℝ X X)
  have hw : g (d,ρ⁻¹ • d) ≠ 0 := by
    change ⟪d,d⟫_ℝ - ⟪d,ρ⁻¹ • d⟫_ℝ ≠ 0
    rw [real_inner_smul_right,← one_sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr hn))) (inner_self_ne_zero.mpr hd)
  refine exceptional A g (d,ρ⁻¹ • d) hw
    (fun t a => ∃ x y, ⟪d,x⟫_ℝ = 1 ∧ ⟪d,y⟫_ℝ = 1 ∧
      K x + t • d = a • x ∧ K y + t • d = (ρ*a) • y) ?_ ?_
  · rintro t a ⟨x,y,hx,hy,ex,ey⟩
    refine ⟨(x,y),?_,?_,?_⟩
    · intro eq
      have hz : x = 0 := congrArg Prod.fst eq
      simp [hz] at hx
    · change ⟪d,x⟫_ℝ - ⟪d,y⟫_ℝ = 0
      rw [hx,hy,sub_self]
    · apply Prod.ext ex
      change ρ⁻¹ • K y + t • (ρ⁻¹ • d) = a • y
      rw [smul_comm t,← smul_add,ey,smul_smul,inv_mul_cancel_left₀ hρ]
  · rintro t u a ⟨x,_,hx,_,ex,_⟩ ⟨y,_,hy,_,ey,_⟩
    exact unique sym hx hy ex ey

assert_kernel_only exceptional
assert_kernel_only unique
assert_kernel_only one
assert_kernel_only two
end Generic
end TetraStereo.Engine.RingSaddle.Passage
end
