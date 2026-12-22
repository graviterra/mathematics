import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteSigns
import TetraStereo.Engine.RingRotorRefJetVertical

/-!
# Increasing the rank on the visible directions

The common quiet space is the intersection of all velocity kernels
at any one position. Append its orthogonal projection to the return
derivative so that the remaining rank defect counts only visible modes.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Endpoint Refocus
open scoped InnerProductSpace Topology

namespace VariableTime
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T D : X →L[ℝ] X} {U : X → ℝ} {F : X → X} {L : Set ℝ}
  {h t k : ℝ} {x y z d p : X} {n m : ℕ}


variable [FiniteDimensional ℝ X]

theorem visible (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hd : d ∉ quiet A T L) (x : X) :
    ∃ t ∈ L, ∃ p : X, verticalBlock r.complete |t| (x,p) d ≠ 0 := by
  by_contra! no
  obtain ⟨w,u,hw,hu,mw⟩ := linear_response A d
  refine hd ⟨w,u,hw,hu,mw,?_⟩
  intro t ht
  rcases eq_or_ne t 0 with rfl|hn
  · simp [hw]
  have flat : ∀ s, arrive r.complete |t| x 0 d s = arrive r.complete |t| x 0 d 0 := by
    by_contra bad
    obtain ⟨p,hp,_⟩ := sees_in_window r.complete ha bad
      (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
    exact hp (no t ht p)
  obtain ⟨q,v,hq,hv,mq,test⟩ := r.quiet_of_flat (abs_pos.mpr hn) flat
  have eq : w = q := funext fun s =>
    (mw.unique A.contDiff mq (hw.trans hq.symm) (hu.trans hv.symm) s).1
  rw [eq]
  simpa only [abs_abs] using test |t| (mem_singleton _)

theorem column (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ L) (hn : h ≠ 0) (hx : ∀ w ∈ quiet A T L, D w = 0)
    (hb : (D + (quiet A T L).starProjection).range ≠ ⊤) (x : X) :
    ∃ t ∈ L, ∃ p v : X,
      verticalBlock r.complete |t| (rev (r.complete.atTime |t| (x,p))) v ∈ (quiet A T L)ᗮ ∧
      verticalBlock r.complete |t| (rev (r.complete.atTime |t| (x,p))) v ∉
        (D + (quiet A T L).starProjection).range := by
  let C := D + (quiet A T L).starProjection
  have he : C.rangeᗮ ≠ ⊥ := fun e => hb (Submodule.orthogonal_eq_bot_iff.mp e)
  obtain ⟨d,hd,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  have vis : d ∉ quiet A T L := by
    intro hm
    apply ne
    refine inner_self_eq_zero.mp (hd d ⟨d,?_⟩)
    change D d + (quiet A T L).starProjection d = d
    rw [hx d hm,zero_add,Submodule.starProjection_eq_self_iff]
    exact hm
  obtain ⟨t,ht,p,hp⟩ := visible r ha vis x
  let v := verticalBlock r.complete |t| (x,p) d
  refine ⟨t,ht,p,v,?_,fun hv => hp ?_⟩
  · intro w hw
    rw [real_inner_comm,reciprocity r.complete r.regular r.work,
      r.quiet_vertical hl hn hw ht,inner_zero_left]
  · have eq := (Submodule.mem_orthogonal _ _).mp hd _ hv
    rw [reciprocity r.complete r.regular r.work] at eq
    exact inner_self_eq_zero.mp eq

theorem increase {W : Submodule ℝ X} (hi : ∀ u, D u ∈ Wᗮ)
    (hb : (D + W.starProjection).range ≠ ⊤) (hd : d ∉ (D + W.starProjection).range) :
    ∃ l : X →L[ℝ] ℝ, (∀ w ∈ W, l w = 0) ∧
      (D + l.smulRight d + W.starProjection).ker < (D + W.starProjection).ker := by
  let C := D + W.starProjection
  have hk : C.ker ≠ ⊥ := by
    intro he
    exact hb (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp he)))
  obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hz : u ∈ Wᗮ := by
    have hy : W.starProjection u ∈ Wᗮ := by
      rw [eq_neg_of_add_eq_zero_right (show D u + W.starProjection u = 0 from hu)]
      exact Wᗮ.neg_mem (hi u)
    exact (Submodule.starProjection_apply_eq_zero_iff W).mp
      (inner_self_eq_zero.mp (hy _ (W.starProjection_apply_mem u)))
  let l : X →L[ℝ] ℝ := innerSL ℝ u
  have hl : l u ≠ 0 := fun e => hn (inner_self_eq_zero.mp e)
  refine ⟨l,fun w hw => (real_inner_comm _ _).trans (hz w hw),?_⟩
  rw [add_right_comm]
  constructor
  · intro w hw
    change C w + l w • d = 0 at hw
    by_cases h : l w = 0
    · simpa [h] using hw
    · have hm : l w • d ∈ C.range := by
        rw [eq_neg_of_add_eq_zero_right hw]
        exact C.range.neg_mem ⟨w,rfl⟩
      exact (hd ((Submodule.smul_mem_iff _ h).mp hm)).elim
  · intro h
    have hw := h hu
    change C u + l u • d = 0 at hw
    rw [show C u = 0 from hu,zero_add] at hw
    have he := (smul_eq_zero.mp hw).resolve_left hl
    exact hd (by rw [he]; exact C.range.zero_mem)

assert_kernel_only visible
assert_kernel_only column
assert_kernel_only increase

end VariableTime

end TetraStereo.Engine.RingSaddle.Passage
end
