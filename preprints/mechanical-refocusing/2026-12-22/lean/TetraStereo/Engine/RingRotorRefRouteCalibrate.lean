import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteNine

/-!
# One nonlinear calibration suffices for any number of linear readings
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n j : ℕ}
    {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

theorem one_calibration (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hn : h ≠ 0)
    (hj : One 4 (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|)) :
    ∃ R : X →L[ℝ] X, ∃ hr : R.toLinearMap.IsSymmetric, near I e H = near K f R ∧
      ∀ t : ℝ, fderiv ℝ (posMap (splitField I e H hh).complete t) (0,0) =
        fderiv ℝ (posMap (splitField K f P hp).complete t) (0,0) →
        posMap (splitField K f P hp).complete t = posMap (splitField K f R hr).complete t := by
  let D := near I e H - near K f P
  have a := splitField I e H hh
  have b := splitField K f P hp
  have af := mixed_analytic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have ag := mixed_analytic (Finset.univ.sigma K) (fun p => f p.1 p.2) P
  have c := mixed_cubic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have g := mixed_cubic (Finset.univ.sigma K) (fun p => f p.1 p.2) P
  have hd : D.toLinearMap.IsSymmetric :=
    (derivative_symmetric a.work a.regular (c.derivative a.regular)).sub
      (derivative_symmetric b.work b.regular (g.derivative b.regular))
  have hs (x : X) : D x ∈ quiet (P + det K f) (det K f) {h} := by
    have hz := difference_quiet (L := {h}) hf hp c af a.work (hg := a.complete)
      (fun t ht => by rw [mem_singleton_iff.mp ht]; exact hj.symm) x
    rw [ContinuousLinearMap.sub_apply,← neg_sub]
    exact Submodule.neg_mem _ hz
  have hr : (P+D).toLinearMap.IsSymmetric := hp.add hd
  refine ⟨P+D,hr,?_,?_⟩
  · unfold D near nearMatrix
    abel
  intro t ht
  have dr : fderiv ℝ (field I e H) 0 = near K f P + D := by
    change fderiv ℝ (mixed _ _ _) 0 = near K f P + D
    rw [c.derivative a.regular]
    change near I e H = _
    unfold D
    abel
  exact retune b g ag (mem_singleton h) hn D hd hs (splitField K f (P+D) hr).complete
    (fun x => by simp only [mixed,ContinuousLinearMap.add_apply]; abel)
    a.complete af c.still dr t ht.symm


/-- Once a single nonlinear sample has determined the profiles,
the first derivatives determine all the other samples. -/
theorem extrapolate (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hn : h ≠ 0)
    (hj : One 4 (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (hs : Same I e K f) (t : ℝ)
    (ht : fderiv ℝ (posMap (splitField I e H hh).complete t) (0,0) =
        fderiv ℝ (posMap (splitField K f P hp).complete t) (0,0)) :
    posMap (splitField I e H hh).complete t = posMap (splitField K f P hp).complete t := by
  obtain ⟨R,hr,cn,eq⟩ := one_calibration hf hh hp hn hj
  rw [eq t ht]
  exact (show ∀ (F G : X → X) (f : Complete F) (g : Complete G),
    F = G → posMap f t = posMap g t from fun _ _ _ _ h => by cases h; rfl)
    _ _ _ _ (field_eq he hf cn hs)

assert_kernel_only one_calibration
assert_kernel_only extrapolate

end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
