import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderPointParity

/-!
# Affine symmetries of every sampled phase map

Any orthogonal change within the reversing space and any translation in
the fixed space commute with the sampled motions. Pullback by these
isometries preserves the survey even for a matching smooth rival.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h t k : ℝ} {x y d : X}

variable {R : X ≃ₗᵢ[ℝ] X} {c : X} {q v : ℝ → X}

theorem pull_motion (m : Motion G q v) (R : X ≃ₗᵢ[ℝ] X) (c : X) :
    Motion (fun x => R.symm (G (R x + c)))
      (fun t => R.symm (q t - c)) (fun t => R.symm (v t)) := by
  let J := R.symm.toLinearIsometry.toContinuousLinearMap
  constructor
  · intro t
    exact J.hasFDerivAt.comp_hasDerivAt t ((m.position t).sub_const c)
  · intro t
    rw [R.apply_symm_apply,sub_add_cancel]
    exact J.hasFDerivAt.comp_hasDerivAt t (m.velocity t)

theorem pull_complete (hg : Complete G) (R : X ≃ₗᵢ[ℝ] X) (c : X) :
    Complete (fun x => R.symm (G (R x + c))) := by
  intro x y
  obtain ⟨q,v,hq,hv,m⟩ := hg (R x+c) (R y)
  exact ⟨_,_,by simp [hq],by simp [hv],pull_motion m R c⟩

theorem pull_regular (hd : ContDiff ℝ 1 G) (R : X ≃ₗᵢ[ℝ] X) (c : X) :
    ContDiff ℝ 1 (fun x => R.symm (G (R x + c))) :=
  R.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp
    (hd.comp (R.toLinearIsometry.toContinuousLinearMap.contDiff.add contDiff_const))

variable [FiniteDimensional ℝ X]

theorem Split.affine_reading (r : Split F U A T) (ht : t ∈ L)
    (hr : ∀ z, R z - z ∈ flipSpace A T L) (hc : c ∈ fixedSpace A T L)
    (hp : ∀ e j, Resonance A T L e j → ⟪e,y⟫_ℝ = Real.cos (j*t) * ⟪e,x⟫_ℝ)
    (u : Resonance A T L d k) :
    ⟪d,R y + c⟫_ℝ = Real.cos (k*t) * ⟪d,R x + c⟫_ℝ := by
  by_cases hf : changesSign L k
  · have aux : flipSpace A T L ≤
        LinearMap.ker (innerSL ℝ (y - Real.cos (k*t) • x)).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro e ⟨j,w,hw⟩
      change ⟪y - Real.cos (k*t) • x,e⟫_ℝ = 0
      rw [real_inner_comm,inner_sub_right,real_inner_smul_right,hp e j w,
        r.same_signs u w (iff_of_true hf hw) t ht,sub_self]
    have a : d ∈ flipSpace A T L := Submodule.subset_span ⟨k,u,hf⟩
    have b : R.symm d ∈ flipSpace A T L := by
      have b := (flipSpace A T L).sub_mem a (hr (R.symm d))
      rwa [R.apply_symm_apply,sub_sub_cancel] at b
    have eq : ⟪y - Real.cos (k*t) • x,R.symm d⟫_ℝ = 0 := aux b
    rw [inner_sub_left,real_inner_smul_left,← R.inner_map_eq_flip,← R.inner_map_eq_flip,
      real_inner_comm d,real_inner_comm d,sub_eq_zero] at eq
    rw [inner_add_right,inner_add_right,hc.2 _ a,add_zero,add_zero,eq]
  · have pos := (Real.sin_eq_zero_iff_cos_eq.mp (u.times t ht)).resolve_right
      (fun p => hf ⟨t,ht,p⟩)
    have fix (z : X) : ⟪d,R z⟫_ℝ = ⟪d,z⟫_ℝ := by
      have p := u.perp_flipSpace r.symm hf _ (hr z)
      rwa [real_inner_comm,inner_sub_right,sub_eq_zero] at p
    rw [inner_add_right,inner_add_right,fix,fix,hp d k u,pos,one_mul,one_mul]

theorem Split.affine_phase (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hr : ∀ z, R z - z ∈ flipSpace A T L) (hc : c ∈ fixedSpace A T L)
    (ht : t ∈ L) (z : X × X) :
    r.complete.atTime t (R z.1 + c,R z.2) =
      (R (r.complete.atTime t z).1 + c,R (r.complete.atTime t z).2) := by
  have move (a : X) {b : X} (hb : b ∈ fixedSpace A T L) :
      R a + b - a ∈ quiet A T L := by
    rw [quiet_eq_span r.symm hl hn,add_sub_right_comm]
    exact (resonantSpace A T L).add_mem (flipSpace_le (hr a)) hb.1
  have move' (a : X) : R a - a ∈ quiet A T L := by
    simpa only [add_zero] using move a (fixedSpace A T L).zero_mem
  let w := (R z.1 + c,R z.2)
  have mv := r.same_outside hl hn (G := F) (fun _ => by simp)
    (r.complete.run w) (r.complete.run z)
    (by rw [r.complete.start,r.complete.start]; exact move _ hc)
    (by rw [r.complete.start,r.complete.start]; exact move' _) t
  have read (a : X × X) (d : X) (k : ℝ) (u : Resonance A T L d k) :
      ⟪d,(r.complete.atTime t a).1⟫_ℝ = Real.cos (k*t) * ⟪d,a.1⟫_ℝ ∧
      ⟪d,(r.complete.atTime t a).2⟫_ℝ = Real.cos (k*t) * ⟪d,a.2⟫_ℝ := by
    have p := (r.axis d k u).reads (u.times t ht)
    have e := And.intro (p _ _ (r.complete.run a)) (p.velocity (r.complete.run a))
    rw [r.complete.start] at e
    exact e
  apply Prod.ext
  · apply quiet_ext (T := T) r.symm hl hn
    · simpa only [Complete.atTime,sub_sub_sub_cancel_right] using (quiet A T L).sub_mem mv.1
        (move (r.complete.atTime t z).1 hc)
    intro d k u
    exact (read w d k u).1.trans (r.affine_reading ht hr hc
      (fun e j p => (read z e j p).1) u).symm
  · apply quiet_ext (T := T) r.symm hl hn
    · simpa only [Complete.atTime,sub_sub_sub_cancel_right] using (quiet A T L).sub_mem mv.2
        (move' (r.complete.atTime t z).2)
    intro d k u
    have eq := r.affine_reading ht hr (fixedSpace A T L).zero_mem
      (fun e j p => (read z e j p).2) u
    rw [add_zero,add_zero] at eq
    exact (read w d k u).2.trans eq.symm

theorem Split.pull_equivalent (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hr : ∀ z, R z - z ∈ flipSpace A T L) (hc : c ∈ fixedSpace A T L)
    (hg : Complete G) (hd : ContDiff ℝ 1 G)
    (hp : ∀ t ∈ L, r.complete.atTime t = hg.atTime t) :
    observation F L = observation (fun x => R.symm (G (R x + c))) L := by
  unfold observation
  refine congrArg (fun S => closure (possible S))
    (phase_travel r.complete (pull_complete hg R c) r.regular (pull_regular hd R c) ?_)
  intro t ht
  funext z
  have eq := (pull_complete hg R c).actual (pull_regular hd R c)
    (pull_motion (hg.run (R z.1+c,R z.2)) R c) t
  rw [hg.start] at eq
  simp only [add_sub_cancel_right,R.symm_apply_apply,Prod.mk.eta] at eq
  have ph := r.affine_phase hl hn hr hc ht z
  rw [hp t ht] at ph
  rw [hp t ht]
  refine Eq.trans ?_ eq.symm
  change hg.atTime t z = (R.symm ((hg.atTime t (R z.1+c,R z.2)).1 - c),
    R.symm (hg.atTime t (R z.1+c,R z.2)).2)
  rw [ph]
  simp

assert_kernel_only pull_motion
assert_kernel_only pull_complete
assert_kernel_only pull_regular
assert_kernel_only Split.affine_reading
assert_kernel_only Split.affine_phase
assert_kernel_only Split.pull_equivalent

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
