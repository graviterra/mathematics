import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCentralBarrier
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Linear coordinates, collision sets and identification
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Punctured

open Set
open scoped InnerProductSpace

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {Ω : Set X} {U V : X → ℝ} {F G : X → X} {a A h : ℝ}
  {x : X} {q v : ℝ → X} {L M : Set ℝ}

/-- Agreement only inside the stated domain suffices. -/
theorem Clear.transfer (m : Clear Ω F q v) (he : ∀ x ∈ Ω, F x = G x) :
    Clear Ω G q v := by
  refine ⟨⟨m.1.position,fun t => ?_⟩,m.2⟩
  rw [← he _ (m.2 t)]
  exact m.1.velocity t

theorem reports_eq (he : ∀ x ∈ Ω, F x = G x) (L : Set ℝ) :
    reports Ω F L = reports Ω G L := by
  have hs : spectrum Ω F L = spectrum Ω G L := by
    funext x y
    ext k
    constructor
    · rintro ⟨q,v,t,m,ht,hq,hv,e⟩
      exact ⟨q,v,t,m.transfer he,ht,hq,hv,e⟩
    · rintro ⟨q,v,t,m,ht,hq,hv,e⟩
      exact ⟨q,v,t,m.transfer (fun z hz => (he z hz).symm),ht,hq,hv,e⟩
  unfold reports
  rw [hs]

variable [FiniteDimensional ℝ X]

theorem BarrierSystem.patch (f : BarrierSystem Ω F U a A) (hx : x ∈ Ω) (p : X) :
    Patch Ω F (x,p) := by
  obtain ⟨H,Q,c⟩ := f.models (kinetic p + U x + 1)
  exact c.patch hx (lt_add_one _)

theorem BarrierSystem.test (f : BarrierSystem Ω F U a A) (hv : WorkOn Ω G V)
    (hh : 0 < h) (hl : h ∈ closure L)
    (hr : Reversible (Passage.limit (spectrum Ω F L)) (fun x => V x.val)) :
    ∀ x ∈ Ω, F x = G x := by
  intro x hx
  have hd := f.work.flat f.floor hh (f.work.minus hv) (f.work.test hv hl hr) (f.patch hx)
  exact sub_eq_zero.mp hd

theorem BarrierSystem.recovers (f : BarrierSystem Ω F U a A) (hv : WorkOn Ω G V)
    (hh : 0 < h) (hl : h ∈ closure L) (he : reports Ω F L = reports Ω G M) :
    ∀ x ∈ Ω, F x = G x := by
  intro x hx
  have hd := f.work.flat f.floor hh (f.work.minus hv) (f.work.learn hv hl he) (f.patch hx)
  exact sub_eq_zero.mp hd

theorem BarrierSystem.iff (f : BarrierSystem Ω F U a A) (hv : WorkOn Ω G V)
    (hh : 0 < h) (hl : h ∈ closure L) :
    reports Ω F L = reports Ω G L ↔ ∀ x ∈ Ω, F x = G x :=
  ⟨f.recovers hv hh hl,fun he => reports_eq he L⟩

variable [FiniteDimensional ℝ Y]

/-- Pulling back a potential by J pulls back its force by the adjoint. -/
theorem pull_work (J : Y →L[ℝ] X) {y : Y}
    (hu : HasFDerivAt U (innerSL ℝ (-x)) (J y)) :
    HasFDerivAt (U ∘ J) (innerSL ℝ (-J.adjoint x)) y := by
  convert hu.comp y J.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro z
  simp [ContinuousLinearMap.adjoint_inner_left]

theorem BarrierSystem.pull (f : BarrierSystem Ω F U a A) (J : Y →L[ℝ] X) :
    BarrierSystem (J ⁻¹' Ω) (fun y => J.adjoint (F (J y))) (U ∘ J) a A := by
  refine ⟨fun y hy => pull_work J (f.work _ hy),fun _ hy => f.lower _ hy,?_,fun E => ?_⟩
  · intro y hy
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact f.floor _ hy
  obtain ⟨H,Q,c⟩ := f.models E
  refine ⟨fun y => J.adjoint (H (J y)),Q ∘ J,fun y => pull_work J (c.work _),
    J.adjoint.contDiff.comp (c.regular.comp J.contDiff),?_,?_,fun _ hy ht => c.cover _ hy ht⟩
  · obtain ⟨K,hk⟩ := c.bound
    exact ⟨‖J.adjoint‖ * K,fun y => (J.adjoint.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hk _) (norm_nonneg _))⟩
  · intro y hy
    obtain ⟨hx,hf,hq⟩ := c.agree (J y) hy
    exact ⟨hx,congrArg J.adjoint hf,hq⟩

assert_kernel_only Clear.transfer
assert_kernel_only reports_eq
assert_kernel_only BarrierSystem.patch
assert_kernel_only BarrierSystem.test
assert_kernel_only BarrierSystem.recovers
assert_kernel_only BarrierSystem.iff
assert_kernel_only pull_work
assert_kernel_only BarrierSystem.pull

end TetraStereo.Engine.RingSaddle.Passage.Punctured
end
