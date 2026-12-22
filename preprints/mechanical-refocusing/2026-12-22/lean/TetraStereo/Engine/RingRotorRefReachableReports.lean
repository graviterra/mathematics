import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefReachableObstruction
import TetraStereo.Engine.RingRotorVolumeGerm

/-!
# Locally visible pairs below a strict energy cap

A single admissible launch with both positions interior to the patch gives
short routes of actual observed links. The lag need only be in the closure
of the sampled set.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Endpoint Refocus
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {U : X → ℝ} {L : Set ℝ} {h B : ℝ} {x y p : X} {D W : Set X}
  {A T : X →L[ℝ] X} {q v : ℝ → X}

def Reported (S : Spectrum X) (D : Set X) (B : ℝ) (x y : X) :=
  x ∈ D ∧ y ∈ D ∧ link S B x y

theorem Motion.low_endpoint (m : Motion F q v) (hu : Work F U)
    (hl : h ∈ closure L) (hb : kinetic (v 0) < B) :
    Edge (limit (travel F L)) (q 0) (q h) ∧ cost (limit (travel F L)) (q 0) (q h) < B := by
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (m.position t).continuousAt
  have ct : Continuous (fun t => (q 0,q t,a)) :=
    continuous_const.prodMk (cq.prodMk continuous_const)
  have e : a ∈ limit (travel F L) (q 0) (q h) := by
    apply closure_minimal _ (isClosed_closure.preimage ct) hl
    exact fun t ht => subset_closure (s := possible (travel F L))
      ⟨_,⟨_,_,t,m,ht,rfl,rfl,rfl⟩,ha⟩
  exact ⟨⟨a,e⟩,(csInf_le ((hu.limit L).lower _ _) e).trans_lt ha'⟩

theorem Motion.slow_closed (m : Motion F q v) (hu : Work F U)
    (hl : h ∈ closure L) (h₀ : kinetic (v 0) < B) (h₁ : kinetic (v h) < B) :
    link (limit (travel F L)) B (q 0) (q h) := by
  obtain ⟨e,a⟩ := m.low_endpoint hu hl h₀
  have h' := (m.reverse h).low_endpoint hu hl (B := B) (by simpa [kinetic] using h₁)
  simp only [sub_zero,sub_self] at h'
  exact ⟨e,h'.1,a,h'.2⟩

theorem SafeArrival.reported (e : SafeArrival F h D W B x y) (hu : Work F U)
    (hl : h ∈ closure L) (hh : 0 < h) : Reported (limit (travel F L)) D B x y := by
  obtain ⟨q,v,m,rfl,rfl,hv⟩ := e
  have h₀ := hv 0 (left_mem_Icc.mpr hh.le)
  have h₁ := hv h (right_mem_Icc.mpr hh.le)
  exact ⟨h₀.1,h₁.1,m.slow_closed hu hl h₀.2.2.2 h₁.2.2.2⟩

variable [FiniteDimensional ℝ X]

theorem Reported.window (hc : Complete F) (hd : ContDiff ℝ 1 F) (hu : Work F U)
    (hl : h ∈ closure L) (hx : D ∈ 𝓝 x) (hy : D ∈ 𝓝 (hc.atTime h (x,p)).1)
    (hp : kinetic p < B) (hv : kinetic (hc.atTime h (x,p)).2 < B) :
    ∀ᶠ z in 𝓝 (rev (hc.atTime h (x,p))),
      Reported (limit (travel F L)) D B z.1 (hc.atTime h z).1 := by
  let z := rev (hc.atTime h (x,p))
  have hz : hc.atTime h z = rev (x,p) := Census.reversible hc hd h (x,p)
  have ct := hc.at_continuous hd h
  have ck : Continuous (kinetic : X → ℝ) := by unfold kinetic; fun_prop
  have h₁ : ∀ᶠ w in 𝓝 z, w.1 ∈ D := continuous_fst.continuousAt.eventually hy
  have h₂ : ∀ᶠ w in 𝓝 z, (hc.atTime h w).1 ∈ D :=
    ct.fst.continuousAt.eventually (show D ∈ 𝓝 (hc.atTime h z).1 by rw [hz]; exact hx)
  have h₃ : ∀ᶠ w in 𝓝 z, kinetic w.2 < B :=
    (ck.comp continuous_snd).continuousAt.eventually
      (gt_mem_nhds (by simpa [z,rev,kinetic] using hv : kinetic z.2 < B))
  have h₄ : ∀ᶠ w in 𝓝 z, kinetic (hc.atTime h w).2 < B :=
    (ck.comp ct.snd).continuousAt.eventually
      (gt_mem_nhds (show kinetic (hc.atTime h z).2 < B by rw [hz]; simpa [rev,kinetic] using hp))
  filter_upwards [h₁,h₂,h₃,h₄] with w hw hw' hb hb'
  have he := (hc.run w).slow_closed hu hl (B := B) (by rw [hc.start]; exact hb) hb'
  rw [hc.start] at he
  exact ⟨hw,hw',he⟩

theorem Refocus.Split.reaches_reported (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥) (hl : h ∈ closure L)
    (hx : D ∈ 𝓝 x) (hy : D ∈ 𝓝 (r.complete.atTime h (x,p)).1)
    (hp : kinetic p < B) (hv : kinetic (r.complete.atTime h (x,p)).2 < B) :
    Reaches (Reported (limit (travel F L)) D B) x (min (Module.finrank ℝ X)
      (1 + Module.finrank ℝ (verticalBlock r.complete h (rev (r.complete.atTime h (x,p)))).ker)) :=
  r.reaches_of_window ha hh hq (Reported.window r.complete r.regular r.work hl hx hy hp hv)

theorem Refocus.Split.reaches_rest_reports (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥) (hl : h ∈ closure L)
    (hx : F x = 0) (hD : D ∈ 𝓝 x) (hb : 0 < B) :
    Reaches (Reported (limit (travel F L)) D B) x (min (Module.finrank ℝ X)
      (1 + Module.finrank ℝ (verticalBlock r.complete h (x,0)).ker)) :=
  (r.reaches_safe ha hh hq hx hD univ_mem hb).mono
    (fun _ _ e => e.reported r.work hl hh) le_rfl

assert_kernel_only Motion.low_endpoint
assert_kernel_only Motion.slow_closed
assert_kernel_only SafeArrival.reported
assert_kernel_only Reported.window
assert_kernel_only Refocus.Split.reaches_reported
assert_kernel_only Refocus.Split.reaches_rest_reports

end TetraStereo.Engine.RingSaddle.Passage
end
