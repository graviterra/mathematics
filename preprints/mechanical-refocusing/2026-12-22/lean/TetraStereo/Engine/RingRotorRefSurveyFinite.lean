import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSurveyCompression
import TetraStereo.Engine.RingRotorRefClockProjection

/-! # The sign block from zero-budget destinations at a spanning set of starts -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.VariableTime

open Set Filter Endpoint Refocus
open scoped Topology InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {A T P D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L : Set ℝ} {B : Set X}
  {h : ℝ} {x y : X}

def displacements (O : Set (Ticket X)) (W : Submodule ℝ X) (B : Set X) :=
  Submodule.span ℝ {z | ∃ x ∈ B, ∃ y, (x,y,0) ∈ O ∧ z = W.starProjection (x-y)}

variable (r : Split F U A T) (af : AnalyticOnNhd ℝ F univ)
  (hl : h ∈ L) (hn : h ≠ 0)

include r af hl hn in
theorem projected_step (hy : (x,y,0) ∈ observation F L) :
    (resonantSpace A T L).starProjection (x-y) = 0 ∨
    (resonantSpace A T L).starProjection (x-y) = (2:ℝ) • (flipSpace A T L).starProjection x := by
  have hr : y ∈ attainable (Edge (limit (travel F L))) x :=
    ⟨_,Legs.stay.step ⟨0,hy⟩⟩
  rw [closed_routes r af hl hn,attainable_eq r af hl hn,quiet_eq_span r.symm hl hn] at hr
  let W := resonantSpace A T L
  let H := flipSpace A T L
  rcases hr with h|h
  · left
    exact (Submodule.starProjection_apply_eq_zero_iff W).mpr (by simpa using Wᗮ.neg_mem h)
  right
  have eq := (Submodule.starProjection_apply_eq_zero_iff W).mpr h
  have proj : W.starProjection (H.starProjection x) = H.starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (flipSpace_le (H.starProjection_apply_mem _))
  change W.starProjection (x-y) = (2:ℝ) • H.starProjection x
  rw [map_sub,map_sub,map_smul,proj,sub_eq_zero] at eq
  rw [map_sub,eq,sub_sub_cancel]

include r hl hn in
theorem two_projection {t : ℝ} (ht : t ∈ L) (hr : reverses A T L t) (hx : x ∈ B) :
    (2:ℝ) • (flipSpace A T L).starProjection x ∈
      displacements (observation F L) (resonantSpace A T L) B := by
  let y := (r.complete.atTime |t| (x,0)).1
  have hy : (x,y,0) ∈ observation F L := by
    unfold observation
    rw [← travel_abs_image F L]
    exact Clock.rest_report r.complete (mem_image_of_mem _ ht) x
  have a : Arrival F |t| x y := ⟨_,_,r.complete.run (x,0),by rw [r.complete.start],rfl⟩
  have h := arrival_flip r hl hn ht hr a
  rw [quiet_eq_span r.symm hl hn,flip_apply] at h
  refine Submodule.subset_span ⟨x,hx,y,hy,?_⟩
  let W := resonantSpace A T L
  let H := flipSpace A T L
  have eq := (Submodule.starProjection_apply_eq_zero_iff W).mpr h
  have proj : W.starProjection (H.starProjection x) = H.starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr (flipSpace_le (H.starProjection_apply_mem _))
  rw [map_sub,map_sub,map_smul,proj,sub_eq_zero] at eq
  change (2:ℝ) • H.starProjection x = W.starProjection (x-y)
  rw [map_sub,eq,sub_sub_cancel]

include r af hl hn in
theorem zero_span (hb : resonantSpace A T L ≤ Submodule.span ℝ B) :
    displacements (observation F L) (resonantSpace A T L) B = flipSpace A T L := by
  let H := flipSpace A T L
  let C := displacements (observation F L) (resonantSpace A T L) B
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨x,_,y,hy,rfl⟩
    rcases projected_step r af hl hn hy with e|e
    · rw [e]; exact H.zero_mem
    rw [e]; exact H.smul_mem _ (H.starProjection_apply_mem _)
  refine Submodule.span_le.mpr ?_
  rintro d ⟨k,m,t,ht,neg⟩
  have sub : Submodule.span ℝ B ≤ C.comap H.starProjection.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    have a := two_projection r hl hn ht ⟨d,k,m,neg⟩ hx
    simpa only [Submodule.mem_comap,ContinuousLinearMap.coe_coe,smul_smul,
      inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul] using C.smul_mem ((2:ℝ)⁻¹) a
  have hd : d ∈ H := Submodule.subset_span ⟨k,m,t,ht,neg⟩
  have mem : H.starProjection d ∈ C := sub (hb (flipSpace_le hd))
  rwa [Submodule.starProjection_eq_self_iff.mpr hd] at mem

include r af hl hn in
theorem finite_signs (s : Split G V P D) (ag : AnalyticOnNhd ℝ G univ)
    (hb : resonantSpace A T L ≤ Submodule.span ℝ B) :
    observation F L = observation G L ↔
      record (limit (travel F L)) = record (limit (travel G L)) ∧
      displacements (observation F L) (resonantSpace A T L) B =
        displacements (observation G L) (resonantSpace A T L) B := by
  constructor
  · intro e
    exact ⟨((compression r s af ag hl hn).mp e).1,by rw [e]⟩
  rintro ⟨he,hd⟩
  obtain ⟨hw,hg⟩ := from_origin r s af ag hl hn he
  rw [zero_span r af hl hn hb,hw,zero_span s ag hl hn (hw ▸ hb)] at hd
  exact (r.spectralData_iff s (subset_closure hl) hn).mpr
    (Prod.ext hw (Prod.ext hd hg))

assert_kernel_only displacements
assert_kernel_only projected_step
assert_kernel_only two_projection
assert_kernel_only zero_span
assert_kernel_only finite_signs

end TetraStereo.Engine.RingSaddle.Passage.VariableTime
end
