import TetraStereo.Combinatorics.LeapCollisionChain

namespace TetraStereo.Combinatorics.Universal.Collision
open Filter Topology
open scoped InnerProductSpace
noncomputable section

/-! # A local dichotomy for affine readings of independent unit projectors

A nonzero tangent kernel yields a path of exact collisions. The common
reading can vary with time. An isolated fiber at the original pose is
consistent with nearby collisions. Additional equations restricting the
admissible configurations would require a separate argument. -/

variable {I : Type} [Fintype I] {d : ℕ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem dichotomy (M : Reading I d Y) (p : Pose I d) (hp : Units p) :
    (M.Separates p ↔ M.Regular p) ∧ (M.Regular p ↔ M.Stable p) ∧
    (M.Stable p ∨
      ∃ v, v ≠ 0 ∧ Tangent p v ∧ fderiv ℝ M.observe p v = 0 ∧
        Continuous (curve p v) ∧ curve p v 0 = p ∧ HasDerivAt (curve p v) v 0 ∧
        ∀ U ∈ 𝓝 p, ∀ᶠ t : ℝ in 𝓝[>] 0,
          curve p v t ∈ U ∧ curve p v (-t) ∈ U ∧
          Units (curve p v t) ∧ Units (curve p v (-t)) ∧
          curve p v t ≠ curve p v (-t) ∧
          projector (curve p v t) ≠ projector (curve p v (-t)) ∧
          M.observe (curve p v t) = M.observe (curve p v (-t))) := by
  obtain ⟨e,f⟩ := M.local_iff hp
  refine ⟨e,f,?_⟩
  by_cases h : M.Regular p
  · exact Or.inl (f.mp h)
  unfold Reading.Regular at h
  push Not at h
  obtain ⟨v,ht,hz,hv⟩ := h
  exact Or.inr ⟨v,hv,ht,hz,continuous_curve p v,curve_zero p v,curve_deriv p v,
    fun _ => M.collision hp ht hv hz⟩

namespace Triene
open Patch.Fiber.Conic.Triple
variable {n : ℕ}

/-- Retaining all the raw measurements distinguishes the constructed
projectors even when the chosen affine outputs agree. -/
theorem faithful {p q : Normals n} (h : table p = table q) :
    projector p = projector q := by
  funext i j k
  have e := congrArg (decode j k).atPoint (congrFun h i)
  simp only [table,Chain.observed_eq,decode_measured] at e
  exact e

theorem lost_information (c : Y) (L : Observations n →L[ℝ] Y) {p v : Normals n}
    (hp : Units p) (ht : Tangent p v) (hv : v ≠ 0)
    (hz : fderiv ℝ (fun q => c + L (table q)) p v = 0)
    {u : Thresholds n} (hu : margin u p) {U : Set (Normals n)} (hU : U ∈ 𝓝 p) :
    ∃ x ∈ U, ∃ y ∈ U, Units x ∧ Units y ∧ margin u x ∧ margin u y ∧
      x ≠ y ∧ projector x ≠ projector y ∧ table x ≠ table y ∧
        c + L (table x) = c + L (table y) := by
  obtain ⟨t,ux,uy,hx,hy,x,y,ne,diff,eq⟩ := (signed_collision c L hp ht hv hz hu hU).exists
  exact ⟨_,ux,_,uy,x,y,hx,hy,ne,diff,fun h => diff (faithful h),eq⟩

end Triene

assert_kernel_only dichotomy
assert_kernel_only Reading.local_iff
assert_kernel_only Reading.collision
assert_kernel_only Reading.secant
assert_kernel_only curve_deriv
assert_kernel_only exact_secant
assert_kernel_only Triene.signed_collision
assert_kernel_only Triene.positive_iff
assert_kernel_only Triene.lost_information

end
end TetraStereo.Combinatorics.Universal.Collision
