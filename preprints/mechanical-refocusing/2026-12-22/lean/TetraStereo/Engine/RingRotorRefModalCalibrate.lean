import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalLinear
import TetraStereo.Engine.RingRotorRefModalRetune
import TetraStereo.Engine.RingRotorRefTransferMinimum

/-! # Unrestricted symmetric backgrounds reduced to common linearization from order five -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

theorem calibrate (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, One 4 (posMap (splitField I e H hh).complete |t|)
      (posMap (splitField K f P hp).complete |t|)) :
    ∃ R : X →L[ℝ] X, ∃ hr : R.toLinearMap.IsSymmetric, near I e H = near K f R ∧
      ∀ t ∈ L, posMap (splitField K f P hp).complete |t| =
        posMap (splitField K f R hr).complete |t| := by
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
  have hs (x : X) : D x ∈ quiet (P + det K f) (det K f) L := by
    have hz := difference_quiet hf hp c af a.work (hg := a.complete)
      (fun t ht => (hj t ht).symm) x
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
  exact retune b g ag hl hn D hd hs (splitField K f (P+D) hr).complete
    (fun x => by simp only [mixed,ContinuousLinearMap.add_apply]; abel)
    a.complete af c.still dr |t| (hj t ht).2.base.symm

omit [FiniteDimensional ℝ X] in
theorem position_observation (hc : Complete F) (hg : Complete G)
    (af : ContDiff ℝ 1 F) (ag : ContDiff ℝ 1 G)
    (he : ∀ t ∈ L, posMap hc |t| = posMap hg |t|) :
    observation F L = observation G L := by
  have eq : (hc.trials (abs '' L)).finish = (hg.trials (abs '' L)).finish := by
    funext p
    obtain ⟨t,ht,et⟩ := p.1.property
    change posMap hc p.1.val p.2 = posMap hg p.1.val p.2
    rw [← et,he _ ht]
  have same : hc.trials (abs '' L) = hg.trials (abs '' L) := by
    unfold Complete.trials at *
    simp only at eq
    rw [eq]
  unfold observation
  rw [← travel_abs_image F,← travel_abs_image G,← hc.table af,← hg.table ag,same]

/-- The output is equality of the actual scaled measures and labelled
observations. The only linear hypothesis concerns the reference. -/
theorem certify (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (ns : 2 ≤ n)
    (rank : ∀ j < n, RankAt J (near I e H) j)
    (hj : ∀ t ∈ L, One (2*n) (posMap (splitField I e H hh).complete |t|)
      (posMap (splitField K f P hp).complete |t|))
    (cap : (∀ i, (I i ∪ K i).card ≤ n) ∨ (∃ r, n = 2*r+1 ∧ ∀ i, (I i).card ≤ r)) :
    observation (field I e H) L = observation (field K f P) L ∧ Same I e K f := by
  obtain ⟨R,hr,cn,eq⟩ := calibrate (I := I) (e := e) hf hh hp hl hn
    (fun t ht => (hj t ht).lower (by omega))
  have strip := (hj h hl).2
  rw [eq h hl] at strip
  have hm := moments he hf hh hr cn hn rank strip
  have hs : Same I e K f := by
    rcases cap with hc | ⟨r,rfl,hc⟩
    · exact same_two hc hm
    · exact same_one hc hm
  have hfield := field_eq he hf cn hs
  have a := splitField I e H hh
  have b := splitField K f P hp
  refine ⟨position_observation a.complete b.complete a.regular b.regular ?_,hs⟩
  intro t ht
  rw [eq t ht]
  exact (show ∀ (F G : X → X) (f : Complete F) (g : Complete G),
    F = G → posMap f |t| = posMap g |t| from fun _ _ _ _ h => by cases h; rfl)
    _ _ _ _ hfield

assert_kernel_only calibrate
assert_kernel_only position_observation
assert_kernel_only certify
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
