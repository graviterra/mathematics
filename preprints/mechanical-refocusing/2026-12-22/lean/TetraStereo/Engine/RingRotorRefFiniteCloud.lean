import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFiniteSpan
import TetraStereo.Engine.RingRotorRefBinary

/-!
# At most twice the dimension in actual destinations suffices

The certificate is existential. A single finite subset preserves every
direction and every proposed second value, including zero. All its points
use original observation times and velocities strictly below budget.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Endpoint Refocus
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F : X → X} {U : X → ℝ} {A T : X →L[ℝ] X} {L : Set ℝ} {h B : ℝ}

namespace FiniteCloud

/-- The rank bound uses one sample per displacement dimension and one per
within-lag variation dimension. The scale on the finite set is preserved
even when all readings of that set vanish. -/
theorem certificate (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ closure L) (hn : h ≠ 0) (x : X) (hb : 0 < B) :
    ∃ S : Finset X, (↑S : Set X) ⊆ range (dest r.complete L x B) ∧
      S.card ≤ Module.finrank ℝ (offsets r.complete L x B) +
        Module.finrank ℝ (quiet A T (closure L))ᗮ ∧
      ∀ (d : X) (a : ℝ), (∀ y ∈ S, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a) ↔
        ∀ y ∈ cloud F L x B, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a := by
  let e := dest r.complete L x B
  let f := family r.complete L x B
  have han (i) : AnalyticOnNhd ℝ (f i) univ := fun p _ => analyticAt_fst.comp
    ((r.complete.analytic_atTime ha i.1 (x,p) (mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id))
  have hw (i) : ∀ᶠ p in 𝓝 0, f i p ∈ range e :=
    (slow_zero hb).mono fun p hp => ⟨(i.1,⟨p,hp⟩),rfl⟩
  obtain ⟨S,hS,hs,pass⟩ := sample x e f han hw (fun i => ⟨i.2,rfl⟩)
  have sub : (↑S : Set X) ⊆ cloud F L x B := hS.trans (in_cloud r.complete)
  refine ⟨S,hS,?_,fun d a => ⟨fun hd => ?_,fun hd y hy => hd y (sub hy)⟩⟩
  · unfold rank e f at hs
    rw [variation_span r ha hl hn x hb] at hs
    exact hs
  by_cases hz : ∀ y ∈ S, ⟪d,y-x⟫_ℝ = 0
  · have he := (pass d 0 (fun y hy => Or.inl (hz y hy))).2 rfl
    have inc : offsets r.complete L x B ≤ LinearMap.ker (innerSL ℝ d).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact he i
    exact fun y hy => Or.inl (inc ((offsets_eq r ha hl hn x hb).2 y hy))
  push Not at hz
  obtain ⟨y,hy,ne⟩ := hz
  have hm : d ∈ missed F L := by
    rw [r.missed_eq]
    exact of_variations r ha hb (x := x) (pass d a hd).1
  obtain ⟨c,hc⟩ := binary_missed r hl hn hm x B
  have eq := ((hd y hy).resolve_left ne).symm.trans ((hc y (sub hy)).resolve_left ne)
  rwa [eq]

/-- A fixed proposed scale passes one positive slice exactly when it
passes the entire closed relation, without any budget restriction. -/
theorem all_edges (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ closure L) (hn : h ≠ 0) (x : X) (hb : 0 < B) (d : X) (a : ℝ) :
    (∀ y ∈ cloud F L x B, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a) ↔
      ∀ y, Edge (limit (travel F L)) x y → ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a := by
  refine ⟨fun hd => ?_,fun hd y hy => hd y (cloud.edge hy)⟩
  have hm := (binary_iff r ha hl hn x hb (d := d)).mpr ⟨a,hd⟩
  rw [r.missed_eq] at hm
  obtain ⟨u,hu,hp⟩ := two_planes r hl hn
  have hc := hd _ (cloud.contains r.complete hu (slow_zero hb).self_of_nhds)
  intro y hy
  rcases hp x y hy with hv|hv
  · exact Or.inl (hv d hm)
  · have he := hv d hm
    rw [inner_sub_right,sub_eq_zero] at he
    rw [inner_sub_right,he,← inner_sub_right]
    exact hc

/-- A certificate drawn under one budget tests every positive budget.
Membership of its own destinations is only required for the drawing budget. -/
theorem all_budgets (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ closure L) (hn : h ≠ 0) (x : X) (hb : 0 < B) :
    ∃ S : Finset X, (↑S : Set X) ⊆ range (dest r.complete L x B) ∧
      S.card ≤ Module.finrank ℝ (offsets r.complete L x B) +
        Module.finrank ℝ (quiet A T (closure L))ᗮ ∧
      ∀ C : ℝ, 0 < C → ∀ (d : X) (a : ℝ),
        (∀ y ∈ S, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a) ↔
        ∀ y ∈ cloud F L x C, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a := by
  obtain ⟨S,hS,hs,pass⟩ := certificate r ha hl hn x hb
  exact ⟨S,hS,hs,fun C hc d a => (pass d a).trans
    ((all_edges r ha hl hn x hb d a).trans (all_edges r ha hl hn x hc d a).symm)⟩

end FiniteCloud

open FiniteCloud

/-- The same finite set tests every candidate direction. If the visible
subspace has dimension m, the bound improves to at most 2m+1. -/
theorem finite_cloud (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ closure L) (hn : h ≠ 0) (x : X) (hb : 0 < B) :
    ∃ S : Finset X, (↑S : Set X) ⊆ cloud F L x B ∧
      (∀ y ∈ S, ∃ t ∈ L, ∃ p : X, kinetic p < B ∧ (r.complete.atTime t (x,p)).1 = y) ∧
      S.card ≤ 2 * Module.finrank ℝ X ∧
      S.card ≤ 2 * Module.finrank ℝ (quiet A T (closure L))ᗮ + 1 ∧
      missed F L = {d | ∃ a : ℝ, ∀ y ∈ S, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a} := by
  obtain ⟨S,hS,hs,pass⟩ := certificate r ha hl hn x hb
  refine ⟨S,hS.trans (in_cloud r.complete),?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := hS hy
    exact ⟨i.1,i.1.property,i.2,i.2.property,hi⟩
  · rw [two_mul]
    exact hs.trans (Nat.add_le_add (Submodule.finrank_le _) (Submodule.finrank_le _))
  · have hd := offsets_rank_le r ha hl hn x hb
    omega
  · ext d
    exact (binary_iff r ha hl hn x hb).trans (exists_congr fun a => (pass d a).symm)

assert_kernel_only FiniteCloud.certificate
assert_kernel_only FiniteCloud.all_edges
assert_kernel_only FiniteCloud.all_budgets
assert_kernel_only finite_cloud

end TetraStereo.Engine.RingSaddle.Passage
end
