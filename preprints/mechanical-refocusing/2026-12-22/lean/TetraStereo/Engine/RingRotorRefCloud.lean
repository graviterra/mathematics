import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGrid

/-!
# Recovering the exact range of missed forces from just one budget slice
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}


/-- Destinations on a single budget slice of the closed observation.
The labels of the durations may be discarded. -/
def cloud (F : X → X) (L : Set ℝ) (x : X) (B : ℝ) :=
  {y | (x,y,B) ∈ observation F L}

def readings (d : X) (S : Set X) := (fun y => ⟪d,y⟫_ℝ) '' S

omit [FiniteDimensional ℝ X] in
theorem cloud.edge (hy : y ∈ cloud F L x B) : Edge (limit (travel F L)) x y := ⟨B,hy⟩

omit [FiniteDimensional ℝ X] in
theorem cloud.contains (hc : Complete F) (hl : h ∈ closure L)
    (hp : kinetic p < B) : (hc.atTime h (x,p)).1 ∈ cloud F L x B := by
  have ht : Continuous (fun t => hc.atTime t (x,p)) :=
    continuous_iff_continuousAt.mpr fun t => (hc.solves (x,p) t).continuousAt
  have hm : Continuous (fun t => (x,(hc.atTime t (x,p)).1,B)) :=
    continuous_const.prodMk (ht.fst.prodMk continuous_const)
  apply closure_minimal _ (isClosed_closure.preimage hm) hl
  exact fun t h' => subset_closure (s := possible (travel F L))
      ⟨kinetic p,⟨_,_,t,hc.run (x,p),h',by rw [hc.start],rfl,by rw [hc.start]⟩,hp⟩

omit [FiniteDimensional ℝ X] [InnerProductSpace ℝ X] in
theorem slow_zero (hb : 0 < B) : ∀ᶠ p : X in 𝓝 0, kinetic p < B :=
  (show Continuous (kinetic : X → ℝ) by unfold kinetic; fun_prop).continuousAt.eventually
    (gt_mem_nhds (by simpa [kinetic] using hb : kinetic (0:X) < B))

/-- The only sampling requirement on a thinned cloud. -/
def hasWindows (hc : Complete F) (L : Set ℝ) (x : X) (D : Set X) :=
  ∀ t ∈ closure L, ∃ p : X, ∀ᶠ a in 𝓝 p, (hc.atTime t (x,a)).1 ∈ D

theorem finite_readings (r : Split F U A T) (hl : h ∈ closure L) (hn : h ≠ 0)
    (hm : d ∈ missed F L)
    (ho : ∀ y ∈ D, Edge (limit (travel F L)) x y) : (readings d D).Finite := by
  rw [r.missed_eq] at hm
  obtain ⟨m,E,he⟩ := signed_frame r hl hn
  apply (Set.finite_range (flips _ x E ⟨d,hm⟩)).subset
  rintro _ ⟨y,hy,rfl⟩
  exact signed_grid E (he x y (ho y hy)) ⟨d,hm⟩

theorem finite_missed (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hw : hasWindows r.complete L x D) (hs : (readings d D).Finite) : d ∈ missed F L := by
  rw [r.missed_eq]
  obtain ⟨_,_,_,o,g⟩ := r.tail
  apply cloud_quiet g o r.complete ha (x := x)
  intro t ht
  obtain ⟨p,hp⟩ := hw t ht
  have hc := r.complete.at_continuous r.regular t
  have hq : Continuous (fun a => ⟪d,(r.complete.atTime t (x,a)).1⟫_ℝ) :=
    continuous_const.inner ((hc.comp (continuous_const.prodMk continuous_id)).fst)
  exact ⟨p,_,finite_locally hs hq.continuousAt (hp.mono fun a he => ⟨_,he,rfl⟩)⟩

/-- Global ambiguity from just one starting position, one positive budget
and destinations alone. There is no equilibrium assumption. -/
theorem one_cloud (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ closure L) (hn : h ≠ 0) (x : X) (hb : 0 < B) :
    missed F L = {d | (readings d (cloud F L x B)).Finite} := by
  ext d
  exact ⟨fun hm => finite_readings r hl hn hm (fun _ hy => cloud.edge hy),
    finite_missed r ha (x := x) (fun _ ht => ⟨0,
      (slow_zero hb).mono fun _ hp => cloud.contains r.complete ht hp⟩)⟩

assert_kernel_only cloud.edge
assert_kernel_only cloud.contains
assert_kernel_only slow_zero
assert_kernel_only finite_readings
assert_kernel_only finite_missed
assert_kernel_only one_cloud

end TetraStereo.Engine.RingSaddle.Passage
end
