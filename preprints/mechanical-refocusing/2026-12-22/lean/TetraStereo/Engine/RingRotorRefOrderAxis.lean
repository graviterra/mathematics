import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderScaling

/-!
# A visible eigendirection for every nonzero displacement

A detector that vanishes on all invisible vectors must see some
eigenvector in their orthogonal complement if it is nonzero.  This uses
the local linearization, whose eigenvalues need not be distinct or negative.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set
open scoped InnerProductSpace
open Endpoint Refocus

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : X → X} {U : X → ℝ} {L : Set ℝ} {h : ℝ}
  {A T P : X →L[ℝ] X} {N : ℝ → X → X}

/-- The local linearization restricts to a symmetric operator on the
orthogonal complement of the invisible space. -/
theorem Cubic.visible_basis (c : Cubic F P A T N) (r : Split F U A T)
    (hl : h ∈ L) (hn : h ≠ 0) :
    ∃ (n : ℕ) (B : OrthonormalBasis (Fin n) ℝ (quiet A T L)ᗮ) (w : Fin n → ℝ),
      ∀ i, P (B i : X) = w i • (B i : X) := by
  let W := quiet A T L
  have hp := derivative_symmetric r.work r.regular (c.derivative r.regular)
  have inv : ∀ z ∈ Wᗮ, P.toLinearMap z ∈ Wᗮ := by
    intro z hz y hy
    have symm : ⟪P y,z⟫_ℝ = ⟪y,P z⟫_ℝ := hp _ _
    change ⟪y,P z⟫_ℝ = 0
    rw [← symm, c.agrees _ (quiet_dark hl hn hy)]
    exact hz _ (quiet_invariant _ hy)
  have sym := hp.restrict_invariant inv
  let n := Module.finrank ℝ Wᗮ
  let B := sym.eigenvectorBasis (show Module.finrank ℝ Wᗮ = n from rfl)
  exact ⟨n,B,sym.eigenvalues rfl,fun i =>
    congrArg Wᗮ.subtype (sym.apply_eigenvectorBasis rfl i)⟩

theorem Cubic.visible_axis (c : Cubic F P A T N) (r : Split F U A T)
    (hl : h ∈ L) (hn : h ≠ 0) (J : X →L[ℝ] Y)
    (hj : ∀ d ∈ quiet A T L, J d = 0) (hne : ∃ d, J d ≠ 0) :
    ∃ z ∈ (quiet A T L)ᗮ, ∃ w : ℝ, P z = w • z ∧ J z ≠ 0 := by
  obtain ⟨n,B,w,hB⟩ := c.visible_basis r hl hn
  let W := quiet A T L
  obtain ⟨d,hd⟩ := hne
  let z : Wᗮ := ⟨d - W.starProjection d, Submodule.sub_starProjection_mem_orthogonal d⟩
  have hz : J (z : X) ≠ 0 := by
    change J (d - W.starProjection d) ≠ 0
    rw [map_sub, hj _ (W.starProjection_apply_mem d), sub_zero]
    exact hd
  by_contra hno
  have hzero (i : Fin n) : J (B i : X) = 0 := by
    by_contra hi
    exact hno ⟨B i, (B i).property, w i, hB i, hi⟩
  have e : ∑ i, ⟪B i,z⟫_ℝ • (B i : X) = (z : X) := by
    simpa only [map_sum,map_smul] using congrArg Wᗮ.subtype (B.sum_repr' z)
  apply hz
  rw [← e]
  simp only [map_sum,map_smul,hzero,smul_zero,Finset.sum_const_zero]

assert_kernel_only Cubic.visible_basis
assert_kernel_only Cubic.visible_axis

end TetraStereo.Engine.RingSaddle.Passage
end
