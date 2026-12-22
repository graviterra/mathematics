import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteExact
import TetraStereo.Engine.RingRotorRefTransferMinimum

/-! # Recovering the two return spaces and one potential from closed reports -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.VariableTime

open Set Filter Endpoint Refocus
open scoped Topology InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T P D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L : Set ℝ}
  {h : ℝ} {x y : X} {n : ℕ}


/-- Discard the symmetric cost and retain the sum of directional
cost differences along routes starting at zero. -/
def record (S : Spectrum X) : Set (X × ℝ) :=
  attainable (fun x y : X × ℝ => Edge S x.1 y.1 ∧ y.2 = x.2 + bias S x.1 y.1) (0,0)

def antipodes (S : Spectrum X) := {x : X | -x ∈ attainable (Edge S) x}

omit [InnerProductSpace ℝ X] in
theorem recorded {S : Spectrum X} (hr : Reversible S U) (x : X) (c : ℝ) :
    (x,c) ∈ record S ↔ x ∈ attainable (Edge S) 0 ∧ c = U x - U 0 := by
  let R := fun x y : X × ℝ => Edge S x.1 y.1 ∧ y.2 = x.2 + bias S x.1 y.1
  have fwd {p : X × ℝ} {m} (e : Legs R (0,0) m p) :
      Legs (Edge S) 0 m p.1 ∧ p.2 = U p.1 - U 0 := by
    induction e with
    | stay => simp [Legs.stay]
    | @step n p q _ h ih =>
      refine ⟨ih.1.step h.1,?_⟩
      rw [h.2,ih.2,bias,hr.difference h.1]
      ring
  constructor
  · rintro ⟨m,e⟩
    exact ⟨⟨m,(fwd e).1⟩,(fwd e).2⟩
  · rintro ⟨⟨m,e⟩,rfl⟩
    refine ⟨m,?_⟩
    induction e with
    | stay => rw [sub_self]; exact Legs.stay
    | @step n p q _ h ih =>
      refine ih.step ⟨h,?_⟩
      change U q - U 0 = U p - U 0 + bias S p q
      rw [bias,hr.difference h]; ring

theorem actual_iff : Edge (travel F L) x y ↔ leg F L x y := by
  rw [← travel_abs_image F L]
  constructor
  · rintro ⟨_,q,v,t,m,⟨s,hs,rfl⟩,hx,hy,_⟩
    exact ⟨s,hs,q,v,m,hx,hy⟩
  · rintro ⟨s,hs,q,v,m,hx,hy⟩
    exact ⟨_,q,v,|s|,m,mem_image_of_mem _ hs,hx,hy,rfl⟩

variable [FiniteDimensional ℝ X]
  (r : Split F U A T) (af : AnalyticOnNhd ℝ F univ) (hl : h ∈ L) (hn : h ≠ 0)
include r af hl hn

/-- Closing individual budget reports introduces no new route endpoints. -/
theorem closed_routes (x : X) :
    attainable (Edge (limit (travel F L))) x = attainable (leg F L) x := by
  have closed (u v : X) (hv : Edge (limit (travel F L)) u v) : v ∈ attainable (leg F L) u := by
    let W := (quiet A T L)ᗮ
    let f := fun p : Ticket X => p.2.1 - p.1
    let g := fun p : Ticket X => p.2.1 -
      (p.1 - (2:ℝ) • (flipSpace A T L).starProjection p.1)
    have hc : IsClosed (W : Set X) := W.closed_of_finiteDimensional
    have H : closure (possible (travel F L)) ⊆ f ⁻¹' (W : Set X) ∪ g ⁻¹' (W : Set X) := by
      apply closure_minimal _ ((hc.preimage (by unfold f; fun_prop)).union
        (hc.preimage (by unfold g; fun_prop)))
      rintro ⟨a,b,c⟩ ⟨k,hk,_⟩
      have e : b ∈ attainable (leg F L) a :=
        ⟨_,Legs.stay.step (actual_iff.mp ⟨k,hk⟩)⟩
      rw [attainable_eq r af hl hn] at e
      exact e
    obtain ⟨b,hb⟩ := hv
    rw [attainable_eq r af hl hn]
    exact H (show (u,v,b) ∈ closure (possible (travel F L)) from hb)
  ext y
  constructor
  · rintro ⟨m,e⟩
    induction e with
    | stay => exact ⟨_,Legs.stay⟩
    | step _ h ih =>
      obtain ⟨_,a⟩ := ih
      obtain ⟨_,b⟩ := closed _ _ h
      exact ⟨_,a.trans b⟩
  · rintro ⟨m,e⟩
    refine ⟨m,?_⟩
    induction e with
    | stay => exact Legs.stay
    | step _ h ih => exact ih.step (actual_iff.mpr h).limit

theorem origin (x : X) (c : ℝ) :
    (x,c) ∈ record (limit (travel F L)) ↔
    x ∈ (resonantSpace A T L)ᗮ ∧ c = U x - U 0 := by
  rw [recorded (r.work.limit L),closed_routes r af hl hn,attainable_eq r af hl hn,
    quiet_eq_span r.symm hl hn]
  simp [resonantSpace]

assert_kernel_only origin
end TetraStereo.Engine.RingSaddle.Passage.VariableTime
end
