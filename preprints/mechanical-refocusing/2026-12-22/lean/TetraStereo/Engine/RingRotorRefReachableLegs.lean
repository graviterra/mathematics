import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefReachablePaths

/-!
# From pairs with a common source to exact forward legs

In a reversible relation each common-source pair gives two forward legs.
A connected space with local routes everywhere then has a single route class.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus
open scoped InnerProductSpace Topology

variable {Y : Type} {R S : Y → Y → Prop} {a b c : Y} {m n k : ℕ}

/-- Each leg starts at the previous endpoint. Only the position is carried
over, so the velocity can be refreshed independently on each leg. -/
inductive Legs {Y : Type} (R : Y → Y → Prop) (a : Y) : ℕ → Y → Prop
  | stay : Legs R a 0 a
  | step {n : ℕ} {b c : Y} : Legs R a n b → R b c → Legs R a (n+1) c

theorem Route.legs (hr : Route R a n b) (hs : Symmetric R) : Legs R a (2*n) b := by
  induction hr with
  | stay => exact Legs.stay
  | @via n y z w _ h₁ h₂ ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    exact (ih.step (hs h₁)).step h₂

theorem Route.mono (hr : Route R a n b) (hs : ∀ ⦃x y⦄, R x y → S x y) :
    Route S a n b := by
  induction hr with
  | stay => exact Route.stay
  | via _ h₁ h₂ ih => exact ih.via (hs h₁) (hs h₂)

theorem Route.trans (hr : Route R a m b) (hs : Route R b n c) :
    Route R a (m+n) c := by
  induction hs with
  | stay => exact hr
  | via _ h₁ h₂ ih => exact ih.via h₁ h₂

theorem Route.reverse (hr : Route R a n b) : Route R b n a := by
  induction hr with
  | stay => exact Route.stay
  | @via n y z w _ h₁ h₂ ih =>
    rw [Nat.add_comm]
    exact (Route.stay.via h₂ h₁).trans ih

theorem Reaches.mono [TopologicalSpace Y] (hr : Reaches R a n)
    (hs : ∀ ⦃x y⦄, R x y → S x y) (hk : n ≤ k) : Reaches S a k := by
  obtain ⟨m,hm,h⟩ := hr
  exact ⟨m,hm.trans hk,h.mono fun _ e => e.mono hs⟩

theorem Reaches.legs [TopologicalSpace Y] (hr : Reaches R a n) (hs : Symmetric R) :
    ∃ m ≤ n, ∀ᶠ b in 𝓝 a, Legs R a (2*m) b := by
  obtain ⟨m,hm,h⟩ := hr
  exact ⟨m,hm,h.mono fun _ e => e.legs hs⟩

/-- No symmetry of the original relation is required for this pair argument. -/
theorem Route.connected [TopologicalSpace Y] [PreconnectedSpace Y]
    (hl : ∀ x, ∃ k, Reaches R x k) (a b : Y) : ∃ n, Route R a n b := by
  let D := {y | ∃ n, Route R a n y}
  have hc : IsClopen D := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr ?_
      intro x hx
      obtain ⟨_,n,_,h⟩ := hl x
      filter_upwards [h] with y hy
      rintro ⟨m,hm⟩
      exact hx ⟨m+n,hm.trans hy.reverse⟩
    · refine isOpen_iff_mem_nhds.mpr ?_
      rintro x ⟨m,hm⟩
      obtain ⟨_,n,_,h⟩ := hl x
      exact h.mono fun _ hy => ⟨m+n,hm.trans hy⟩
  have he : D = univ := hc.eq_univ ⟨a,0,Route.stay⟩
  exact show b ∈ D by rw [he]; exact mem_univ _

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F : X → X} {U : X → ℝ} {h B : ℝ} {x : X} {D W : Set X} {A T : X →L[ℝ] X}

theorem Refocus.Split.local_legs (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥) (x : X) :
    ∃ n ≤ Module.finrank ℝ X, ∀ᶠ y in 𝓝 x, Legs (Arrival F h) x (2*n) y :=
  (r.reaches_arrival ha hh hq x).legs fun _ _ e => e.reverse

theorem Refocus.Split.safe_legs (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥) (hx : F x = 0)
    (hD : D ∈ 𝓝 x) (hW : W ∈ 𝓝 0) (hb : 0 < B) :
    ∃ n ≤ min (Module.finrank ℝ X) (1 + Module.finrank ℝ (verticalBlock r.complete h (x,0)).ker),
      ∀ᶠ y in 𝓝 x, Legs (SafeArrival F h D W B) x (2*n) y :=
  (r.reaches_safe ha hh hq hx hD hW hb).legs fun _ _ e => e.reverse

/-- Global accessibility uses a finite number of steps that may depend on
both endpoints. There is no uniform global count or stochastic conclusion. -/
theorem Refocus.Split.global_legs (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hh : 0 < h) (hq : quiet A T {h} = ⊥) (x y : X) :
    ∃ n, Legs (Arrival F h) x (2*n) y := by
  obtain ⟨n,hr⟩ := Route.connected (fun u => ⟨_,r.reaches_arrival ha hh hq u⟩) x y
  exact ⟨n,hr.legs fun _ _ e => e.reverse⟩

assert_kernel_only Route.legs
assert_kernel_only Route.mono
assert_kernel_only Route.trans
assert_kernel_only Route.reverse
assert_kernel_only Reaches.mono
assert_kernel_only Reaches.legs
assert_kernel_only Route.connected
assert_kernel_only Refocus.Split.local_legs
assert_kernel_only Refocus.Split.safe_legs
assert_kernel_only Refocus.Split.global_legs

end TetraStereo.Engine.RingSaddle.Passage
end
