import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteSpring
import TetraStereo.Engine.RingRotorRefSigns

/-! # Removing constant offsets of observation-equivalent affine competitors

No upper bound on the common schedule is required. The motion from rest
at zero lives in the detector kernel and returns to zero at every sample.
Subtracting it gives the entire centered rival motion. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}

namespace Graph

theorem shifted_complete (s : Split H Z P T) (e : X)
    (eq : ∀ x, G x = H x + e) : ContDiff ℝ 1 G ∧ Complete G := by
  have hd : ContDiff ℝ 1 G := by
    rw [funext eq]
    exact s.regular.add contDiff_const
  obtain ⟨b,_,_,o,_⟩ := s.tail
  have off : Offset G P (b + ‖e‖) := by
    refine ⟨o.paired,fun x => ?_⟩
    rw [eq,add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add_left (o.bound x) _)
  exact ⟨hd,off.complete hd⟩

theorem subtract (s : Split H Z P T) (h0 : H 0 = 0) (e : X)
    (eq : ∀ x, G x = H x + e) (cg : Complete G)
    (dark : ∀ t, T (cg.flow (0,0) t).1 = 0) (t : ℝ) (z : X × X) :
    s.complete.atTime t z = cg.atTime t z - cg.atTime t (0,0) := by
  let a := cg.flow z
  let b := cg.flow (0,0)
  have m : Motion H (fun u => (a u).1 - (b u).1) (fun u => (a u).2 - (b u).2) := by
    refine ⟨fun u => ((cg.run z).position u).sub ((cg.run (0,0)).position u),fun u => ?_⟩
    have hr : H ((a u).1 - (b u).1) = G (a u).1 - G (b u).1 := by
      rw [eq,eq,add_sub_add_right_eq_sub,sub_eq_add_neg,
        s.shift _ (by rw [map_neg,dark,neg_zero]),map_neg]
      have k := s.shift _ (dark u) 0
      rw [zero_add,h0,zero_add] at k
      rw [show H (b u).1 = P (b u).1 from k,sub_eq_add_neg]
    rw [hr]
    exact ((cg.run z).velocity u).sub ((cg.run (0,0)).velocity u)
  have v := s.complete.actual s.regular m t
  simpa only [a,b,cg.start,Prod.fst_zero,Prod.snd_zero,sub_zero,Prod.mk.eta,
    Complete.atTime,Prod.mk_sub_mk] using v

theorem centered (r : Split F U A T) (s : Split H Z P T)
    (hl : h ∈ L) (hn : h ≠ 0) (f0 : F 0 = 0) (h0 : H 0 = 0)
    (e : X) (eq : ∀ x, G x = H x + e) (hw : Work G V)
    (ho : observation F L = observation G L) :
    observation F L = observation H L := by
  obtain ⟨hd,cg⟩ := shifted_complete s e eq
  have dark (t : ℝ) : T (cg.flow (0,0) t).1 = 0 := by
    have mem := (r.hidden_motion (subset_closure hl) hn hw ho
      (r.complete.run (0,0)) (cg.run (0,0))
      (by rw [r.complete.start,cg.start]) (by rw [r.complete.start,cg.start]) t).1
    have a := quiet_dark (subset_closure hl) hn mem
    rw [show r.complete.flow (0,0) t = (0,0) from still _ r.regular f0 t] at a
    simpa using a
  apply (r.phase_iff s.complete s.regular s.work).mpr
  intro t ht
  have same := (r.phase_iff cg hd hw).mp ho t ht
  funext z
  rw [subtract s h0 e eq cg dark,← same,still _ r.regular f0]
  exact (sub_zero _).symm

assert_kernel_only shifted_complete
assert_kernel_only subtract
assert_kernel_only centered
end Graph

end TetraStereo.Engine.RingSaddle.Passage
end
