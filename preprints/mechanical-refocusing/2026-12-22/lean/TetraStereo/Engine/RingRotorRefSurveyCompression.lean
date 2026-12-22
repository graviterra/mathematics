import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSurveyRoutes
import TetraStereo.Engine.RingRotorRefTransferMinimum

/-! # A complete invariant consisting of the origin cost graph and antipodal reachability -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.VariableTime

open Set Filter Endpoint Refocus
open scoped Topology InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T P D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L : Set ℝ}
  {h : ℝ} {x y : X} {n : ℕ}


variable [FiniteDimensional ℝ X]

theorem reflected (r : Split F U A T) (af : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ L) (hn : h ≠ 0) (hx : x ∈ resonantSpace A T L) :
    x ∈ antipodes (limit (travel F L)) ↔ x ∈ flipSpace A T L := by
  let W := resonantSpace A T L
  let H := flipSpace A T L
  have eq : quiet A T L = W := quiet_eq_span r.symm hl hn _
  have unique (z : X) (hz : z ∈ W) (ho : z ∈ Wᗮ) : z = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp ho _ hz)
  change -x ∈ attainable (Edge (limit (travel F L))) x ↔ x ∈ H
  rw [closed_routes r af hl hn,attainable_eq r af hl hn,eq]
  change (-x-x ∈ Wᗮ ∨ -x-(x-(2:ℝ) • H.starProjection x) ∈ Wᗮ) ↔ x ∈ H
  constructor
  · rintro (he|he)
    · have z := unique _ (W.sub_mem (W.neg_mem hx) hx) he
      have hz : (2:ℝ) • x = 0 := by
        rw [two_smul]
        exact (show x+x = -(-x-x) by abel).trans (by rw [z,neg_zero])
      rw [(smul_eq_zero.mp hz).resolve_left (by norm_num)]
      exact H.zero_mem
    · have hp : H.starProjection x ∈ W := flipSpace_le (H.starProjection_apply_mem x)
      have z := unique _ (W.sub_mem (W.neg_mem hx) (W.sub_mem hx (W.smul_mem _ hp))) he
      have hz : (2:ℝ) • (H.starProjection x - x) = 0 := by
        rw [two_smul] at z ⊢
        exact (show H.starProjection x - x + (H.starProjection x - x) =
          -x - (x - (H.starProjection x + H.starProjection x)) by abel).trans z
      exact Submodule.starProjection_eq_self_iff.mp
        (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num)))
  intro he
  right
  rw [Submodule.starProjection_eq_self_iff.mpr he,two_smul,show -x-(x-(x+x)) = 0 by abel]
  exact Wᗮ.zero_mem


theorem from_origin (r : Split F U A T) (s : Split G V P D)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hl : h ∈ L) (hn : h ≠ 0)
    (he : record (limit (travel F L)) = record (limit (travel G L))) :
    resonantSpace A T L = resonantSpace P D L ∧
      outside (resonantSpace A T L) ∘ F = outside (resonantSpace P D L) ∘ G := by
  have base (y : X) (b : ℝ) :
      (y ∈ (resonantSpace A T L)ᗮ ∧ b = U y - U 0) ↔
      (y ∈ (resonantSpace P D L)ᗮ ∧ b = V y - V 0) := by
    rw [← origin r af hl hn,← origin s ag hl hn,he]
  have hv : (resonantSpace A T L)ᗮ = (resonantSpace P D L)ᗮ := by
    ext y
    exact ⟨fun hy => ((base y _).mp ⟨hy,rfl⟩).1,fun hy => ((base y _).mpr ⟨hy,rfl⟩).1⟩
  have hw : resonantSpace A T L = resonantSpace P D L := by
    rw [← Submodule.orthogonal_orthogonal (resonantSpace A T L),hv,Submodule.orthogonal_orthogonal]
  refine ⟨hw,?_⟩
  let W := resonantSpace A T L
  have u : quiet A T L = W := quiet_eq_span r.symm hl hn _
  have v : quiet P D L = W := (quiet_eq_span s.symm hl hn _).trans hw.symm
  funext x
  have p : outside W (F x) = F (outside W x) := by
    rw [← u]
    exact r.outside_force hl hn (fun y => by simp) _
  have q : outside W (G x) = G (outside W x) := by
    rw [← v]
    exact s.outside_force hl hn (fun y => by simp) _
  rw [Function.comp_apply,Function.comp_apply,← hw]
  change outside W (F x) = outside W (G x)
  rw [p,q]
  let z := outside W x
  have hz : z ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
  have hy : F z - G z ∈ Wᗮ := by
    rw [show F z = _ from p.symm,show G z = _ from q.symm,← map_sub]
    exact W.sub_starProjection_mem_orthogonal _
  let y := F z - G z
  have de : HasDerivAt (fun t : ℝ => z+t • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add z
  have H := ((r.work.minus s.work) _).comp_hasDerivAt 0 de
  have const : (fun t : ℝ => (U-V) (z+t • y)) = fun _ => U 0 - V 0 := by
    funext t
    have e := ((base (z+t • y) _).mp ⟨Wᗮ.add_mem hz (Wᗮ.smul_mem t hy),rfl⟩).2
    rw [Pi.sub_apply]; linarith only [e]
  simp only [Function.comp_def,const,zero_smul,add_zero,innerSL_apply_apply,inner_neg_left] at H
  have eq := H.unique (hasDerivAt_const (0:ℝ) (U 0 - V 0))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (neg_eq_zero.mp eq))


/-- Once these two intrinsic sets are formed, single-trip support and the
symmetric part of the costs may be discarded. -/
theorem compression (r : Split F U A T) (s : Split G V P D)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hl : h ∈ L) (hn : h ≠ 0) :
    observation F L = observation G L ↔
      record (limit (travel F L)) = record (limit (travel G L)) ∧
      antipodes (limit (travel F L)) = antipodes (limit (travel G L)) := by
  constructor
  · intro he
    have e : limit (travel F L) = limit (travel G L) := by
      funext x y
      ext b
      exact Set.ext_iff.mp he (x,y,b)
    rw [e]; exact ⟨rfl,rfl⟩
  rintro ⟨e,b⟩
  obtain ⟨hw,hg⟩ := from_origin r s af ag hl hn e
  have hflip : flipSpace A T L = flipSpace P D L := by
    ext x
    constructor
    · intro hx
      have h := flipSpace_le hx
      rw [← reflected s ag hl hn (hw ▸ h),← b,reflected r af hl hn h]
      exact hx
    · intro hx
      have h := flipSpace_le hx
      rw [← reflected r af hl hn (hw.symm ▸ h),b,reflected s ag hl hn h]
      exact hx
  exact (r.spectralData_iff s (subset_closure hl) hn).mpr
    (Prod.ext hw (Prod.ext hflip hg))

assert_kernel_only reflected
assert_kernel_only from_origin
assert_kernel_only compression
end TetraStereo.Engine.RingSaddle.Passage.VariableTime
end
