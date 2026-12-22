import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefReachableWindow

/-!
# Exact trips with refreshed velocities

The unrestricted relation uses positions at one fixed time. Near a stationary
point, the restricted relation keeps the whole trajectory inside the requested
position, velocity and kinetic windows, including the reversed velocity.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Endpoint Refocus
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F : X → X} {U : X → ℝ} {h B : ℝ} {x y : X} {D W : Set X} {A T : X →L[ℝ] X}

/-- One leg, with any new launch velocity. -/
def Arrival (F : X → X) (h : ℝ) (x y : X) :=
  ∃ q v, Motion F q v ∧ q 0 = x ∧ q h = y

/-- A reversible restriction. Even the intermediate positions and velocities
stay in the prescribed windows. -/
def SafeArrival (F : X → X) (h : ℝ) (D W : Set X) (B : ℝ) (x y : X) :=
  ∃ q v, Motion F q v ∧ q 0 = x ∧ q h = y ∧
    ∀ t ∈ Icc 0 h, q t ∈ D ∧ v t ∈ W ∧ -v t ∈ W ∧ kinetic (v t) < B

theorem Arrival.iff_launch (hc : Complete F) (hd : ContDiff ℝ 1 F) :
    Arrival F h x y ↔ ∃ p, (hc.atTime h (x,p)).1 = y := by
  constructor
  · rintro ⟨q,v,m,rfl,rfl⟩
    exact ⟨v 0,congrArg Prod.fst (hc.actual hd m h)⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,_,hc.run (x,p),by rw [hc.start],rfl⟩

theorem Arrival.reverse (e : Arrival F h x y) : Arrival F h y x := by
  obtain ⟨q,v,m,rfl,rfl⟩ := e
  exact ⟨_,_,m.reverse h,by simp,by simp⟩

theorem SafeArrival.arrival (e : SafeArrival F h D W B x y) : Arrival F h x y := by
  obtain ⟨q,v,m,rfl,rfl,_⟩ := e
  exact ⟨_,_,m,rfl,rfl⟩

theorem SafeArrival.reverse (e : SafeArrival F h D W B x y) : SafeArrival F h D W B y x := by
  obtain ⟨q,v,m,rfl,rfl,hs⟩ := e
  refine ⟨_,_,m.reverse h,by simp,by simp,fun t ht => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs (h-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact ⟨h₁,h₃,by simpa using h₂,by simpa [kinetic] using h₄⟩

variable [FiniteDimensional ℝ X]

/-- Compactness in time turns the stationary solution into an open set of
admissible launches. The position and velocity windows can be arbitrarily small. -/
theorem SafeArrival.window (hc : Complete F) (hd : ContDiff ℝ 1 F) (hx : F x = 0)
    (hD : D ∈ 𝓝 x) (hW : W ∈ 𝓝 0) (hb : 0 < B) (h : ℝ) :
    ∀ᶠ z in 𝓝 (rev (hc.atTime h (x,0))), SafeArrival F h D W B z.1 (hc.atTime h z).1 := by
  rw [still hc hd hx,show rev (x,0) = (x,0) by simp [rev]]
  let ok (z : X × X) := z.1 ∈ D ∧ z.2 ∈ W ∧ -z.2 ∈ W ∧ kinetic z.2 < B
  have ho : ∀ᶠ z in 𝓝 (x,(0:X)), ok z := by
    have hn : W ∈ 𝓝 (-(0:X)) := by simpa
    have h₁ : ∀ᶠ z in 𝓝 (x,(0:X)), z.1 ∈ D := continuous_fst.continuousAt.eventually hD
    have h₂ : ∀ᶠ z in 𝓝 (x,(0:X)), z.2 ∈ W := continuous_snd.continuousAt.eventually hW
    have h₃ : ∀ᶠ z in 𝓝 (x,(0:X)), -z.2 ∈ W := continuous_snd.neg.continuousAt.eventually hn
    have h₄ := (continuous_snd.continuousAt (x := (x,(0:X)))).eventually (slow_zero (X := X) hb)
    exact h₁.and (h₂.and (h₃.and h₄))
  have ct : Continuous (Function.uncurry hc.flow) := (hc.continuous hd).comp continuous_swap
  have hv : ∀ᶠ z in 𝓝 (x,(0:X)), ∀ t ∈ Icc 0 h, ok (hc.flow z t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have he : Function.uncurry hc.flow ((x,0),t) = (x,0) := still hc hd hx t
    exact ct.continuousAt.eventually (he.symm ▸ ho)
  exact hv.mono fun z hz => ⟨_,_,hc.run z,by rw [hc.start],rfl,hz⟩

theorem Refocus.Split.reaches_arrival (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥) (x : X) :
    Reaches (Arrival F h) x (Module.finrank ℝ X) := by
  have ho : ∀ᶠ z in 𝓝 (rev (r.complete.atTime h (x,0))),
      Arrival F h z.1 (r.complete.atTime h z).1 :=
    Eventually.of_forall fun z => ⟨_,_,r.complete.run z,by rw [r.complete.start],rfl⟩
  exact (r.spans_of_window ha hh hq ho).reaches r.regular r.work

theorem Refocus.Split.reaches_safe (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥) (hx : F x = 0)
    (hD : D ∈ 𝓝 x) (hW : W ∈ 𝓝 0) (hb : 0 < B) :
    Reaches (SafeArrival F h D W B) x (min (Module.finrank ℝ X)
      (1 + Module.finrank ℝ (verticalBlock r.complete h (x,0)).ker)) := by
  have he := r.reaches_of_window ha hh hq (SafeArrival.window r.complete r.regular hx hD hW hb h)
  rwa [still r.complete r.regular hx,show rev (x,0) = (x,0) by simp [rev]] at he

assert_kernel_only Arrival.iff_launch
assert_kernel_only Arrival.reverse
assert_kernel_only SafeArrival.arrival
assert_kernel_only SafeArrival.reverse
assert_kernel_only SafeArrival.window
assert_kernel_only Refocus.Split.reaches_arrival
assert_kernel_only Refocus.Split.reaches_safe

end TetraStereo.Engine.RingSaddle.Passage
end
