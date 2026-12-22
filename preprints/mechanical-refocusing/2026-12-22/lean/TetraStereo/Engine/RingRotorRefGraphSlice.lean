import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphGeneric

/-! # Slicing a vector spring system along an arbitrary spatial test -/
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ι → E} {k : ι → ℝ} {x y : X} {a b : ℝ}

namespace Generic
open MeasureTheory

/-- Tensor-product coordinates, specified by their two actions on edges. -/
structure Slices (d : ι → E) (J : ι → X →L[ℝ] Y) where
  proj : Y → X →ₗ[ℝ] E
  read : ∀ z i x, ⟪d i,proj z x⟫_ℝ = ⟪z,J i x⟫_ℝ
  lift : ∀ z i y, proj z ((J i).adjoint y) = ⟪z,y⟫_ℝ • d i

namespace Slices
variable (S : Slices d J)

theorem action (k : ι → ℝ) (x : X) (z : Y) :
    S.proj z (linearBonds J k x) = -form d k (S.proj z x) := by
  simp only [linearBonds_apply,assembled,map_sum,S.lift,form_apply,S.read,
    real_inner_smul_right,inner_neg_right,neg_smul,Finset.sum_neg_distrib]

theorem mode (he : linearBonds J k x = (-a) • x) (z : Y) :
    form d k (S.proj z x) = a • S.proj z x := by
  have e := S.action k x z
  rw [he,map_smul,neg_smul,neg_inj] at e
  exact e.symm

theorem detect (ha : a ≠ 0) (he : linearBonds J k x = (-a) • x)
    (hz : ∀ z, S.proj z x = 0) : x = 0 := by
  have j (i : ι) : J i x = 0 := by
    apply ext_inner_left ℝ
    intro z
    rw [← S.read,hz,inner_zero_right,inner_zero_right]
  by_contra ne
  apply smul_ne_zero (neg_ne_zero.mpr ha) ne
  rw [← he]
  simp [linearBonds_apply,assembled,j]

theorem visible_mode {v : E} (hv : Visible d k v)
    (ha : a ≠ 0) (he : linearBonds J k x = (-a) • x)
    (hz : ∀ z, ⟪v,S.proj z x⟫_ℝ = 0) : x = 0 := by
  apply S.detect ha he
  intro z
  by_contra ne
  exact hv a ha _ ne (S.mode he z) (hz z)

include S in
theorem active (hv : ∀ i, Visible d k (d i)) (hl : h ∈ L) (hn : h ≠ 0)
    {i : ι} (ha : ∀ z, T z = 0 → J i z = 0) :
    quiet (linearBonds J k) T L = ⊥ := by
  rw [quiet_eq_span (linearBonds_symm _ _) hl hn]
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro u ⟨a,hu⟩
  exact S.visible_mode (hv i) (pow_ne_zero _ hu.positive.ne') hu.mode
    fun z => by rw [S.read,ha u hu.dark,inner_zero_right]

include S in
theorem site {B : Incidence Ω J} {u : Ω} {v : E} (hv : Visible d k v)
    (hs : ∀ i, ⟪v,d i⟫_ℝ = B.s u i)
    (ha : a ≠ 0) (he : linearBonds J k x = (-a) • x)
    (hz : ∀ z, ⟪B.move u z,x⟫_ℝ = 0) : x = 0 := by
  apply S.visible_mode hv ha he
  intro z
  have eq : ⟪v,S.proj z (linearBonds J k x)⟫_ℝ = ⟪B.move u z,linearBonds J k x⟫_ℝ := by
    simp only [linearBonds_apply,assembled,map_sum,map_smul,S.lift,inner_sum,
      ContinuousLinearMap.adjoint_inner_right,B.shift,real_inner_smul_left,real_inner_smul_right,hs]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he,map_smul,real_inner_smul_right,real_inner_smul_right,hz,mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (neg_ne_zero.mpr ha)

assert_kernel_only action
assert_kernel_only mode
assert_kernel_only detect
assert_kernel_only visible_mode
assert_kernel_only active
assert_kernel_only site
end Slices
end Generic
end TetraStereo.Engine.RingSaddle.Passage
end
