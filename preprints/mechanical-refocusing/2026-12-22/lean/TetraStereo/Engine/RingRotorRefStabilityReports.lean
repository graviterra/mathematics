import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSigns
import TetraStereo.Engine.RingRotorRefStabilityAxis
import TetraStereo.Engine.RingRotorRefClockProjection

/-! # Reversal tickets determine the parity of the rough potential -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real Endpoint Refocus
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {F G : X → X} {U V : X → ℝ} {d : X} {L M : Set ℝ} {k h : ℝ}
    {A T : X →L[ℝ] X}

theorem constrained (u : Axis F d k) (times : ∀ t ∈ L, sin (k*t) = 0)
    (he : observation F L = observation G M) :
    ∀ x y e, (x,y,e) ∈ observation G M → |⟪d,y⟫_ℝ| = |⟪d,x⟫_ℝ| := by
  intro x y e p
  rw [← he] at p
  rcases Axis.signs u times (x := x) (y := y) ⟨e,p⟩ with same|opposite
  · rw [same]
  rw [opposite,abs_neg]

theorem reverse_ticket [FiniteDimensional ℝ X] (r : Split F U A T) (h₀ : F 0 = 0)
    (u : Resonance A T L d k) (hf : changesSign L k)
    (he : observation F L = observation G M) (a : ℝ) :
    (a • d,-(a • d),0) ∈ observation G M := by
  obtain ⟨t,ht,neg⟩ := hf
  have o : observation F (abs '' L) = observation G M := by
    simpa only [observation,travel_abs_image] using he
  have w := Clock.rest_report r.complete (mem_image_of_mem abs ht) (a • d)
  rw [(r.axis d k u).cosine_shift _ r.regular,still _ r.regular h₀,neg,mul_neg_one,neg_smul] at w
  simpa only [o,zero_add] using w

theorem downhill (hv : Work G V) {x y : X} (h : (x,y,0) ∈ observation G M) :
    V y ≤ V x := by
  have c := hv.diff.continuous
  have sub : observation G M ⊆ {p : Ticket X | V p.2.1 ≤ p.2.2 + V p.1} := by
    apply closure_minimal _ (isClosed_le (by fun_prop) (by fun_prop))
    rintro ⟨x,y,b⟩ ⟨_,⟨q,v,t,m,_,rfl,rfl,rfl⟩,hb⟩
    change V (q t) ≤ b + V (q 0)
    change kinetic (v 0) < b at hb
    have h₁ := m.energy hv 0 t
    have h₂ : 0 ≤ kinetic (v t) := by unfold kinetic; positivity
    linarith
  have h' : V y ≤ 0 + V x := sub h
  rwa [zero_add] at h'

theorem even_reversal (hv : Work G V)
    (flip : ∀ a : ℝ, (a • d,-(a • d),0) ∈ observation G M) :
    ∀ a, potential V d (-a) = potential V d a := by
  intro a
  have hl := downhill hv (flip a)
  have hr := downhill hv (flip (-a))
  simp only [neg_smul,neg_neg] at hr
  rw [potential,potential,neg_smul,le_antisymm hl hr]

theorem nonzero_schedule (u : ⟪d,d⟫_ℝ = 1)
    (flip : ∀ a : ℝ, (a • d,-(a • d),0) ∈ observation G M) : ∃ s ∈ M, s ≠ 0 := by
  by_contra! h
  have sub : observation G M ⊆ {p : Ticket X | p.1 = p.2.1} := by
    apply closure_minimal _ (isClosed_eq (by fun_prop) (by fun_prop))
    rintro ⟨x,y,b⟩ ⟨_,⟨q,v,t,m,ht,rfl,rfl,rfl⟩,_⟩
    change q 0 = q t
    rw [h t ht]
  have z : (1:ℝ) • d = -((1:ℝ) • d) := sub (flip 1)
  rw [one_smul] at z
  have h' : (1:ℝ) = -1 := by simpa only [inner_neg_right,u] using congrArg (fun y => ⟪d,y⟫_ℝ) z
  norm_num at h'

assert_kernel_only constrained
assert_kernel_only reverse_ticket
assert_kernel_only downhill
assert_kernel_only even_reversal
assert_kernel_only nonzero_schedule
end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
