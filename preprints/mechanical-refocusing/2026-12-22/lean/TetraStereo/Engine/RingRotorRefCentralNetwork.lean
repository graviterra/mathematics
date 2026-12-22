import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCentralLJ
import TetraStereo.Engine.RingRotorRefCentralPull

/-!
# Every positive lag identifies the total field of a finite Lennard–Jones network

Each term acts on a linear displacement J x. For mass-weighted positions
these can be the physical pair displacements. The admissible domain deletes
the collisions of all included interactions. Translational modes are allowed.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Punctured.LJ

open Set
open scoped InnerProductSpace

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {ε σ : ℝ}

omit [InnerProductSpace ℝ X] in
theorem lower (he : 0 < ε) (σ : ℝ) (x : X) : -ε ≤ energy ε σ x := by
  unfold energy PairForce.energy
  linarith only [mul_nonneg he.le (sq_nonneg (2 * (σ / ‖x‖)^6 - 1))]

structure Term (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  J : X →L[ℝ] Y
  ε : ℝ
  σ : ℝ
  he : 0 < ε
  hs : 0 < σ

variable [FiniteDimensional ℝ X]

theorem system (he : 0 < ε) (hs : 0 < σ) :
    BarrierSystem puncture (force ε σ : X → X) (energy ε σ) ε (8*ε/5) :=
  ⟨work ε σ,fun x _ => lower he σ x,floor he σ,(core he hs).cutoff⟩

variable [FiniteDimensional ℝ Y] {ι : Type} (s : Finset ι) (e : ι → Term X Y)

def domain : Set X := {x | ∀ i ∈ s, (e i).J x ≠ 0}

def potential : X → ℝ := ∑ i ∈ s, (energy (e i).ε (e i).σ) ∘ (e i).J

def field : X → X :=
  ∑ i ∈ s, fun x => (e i).J.adjoint (force (e i).ε (e i).σ ((e i).J x))

theorem network :
    BarrierSystem (domain s e) (field s e) (potential s e)
      (∑ i ∈ s, (e i).ε) (∑ i ∈ s, 8 * (e i).ε / 5) :=
  BarrierSystem.sum s (fun i => (system (e i).he (e i).hs).pull (e i).J)

variable {G : X → X} {V : X → ℝ} {h : ℝ} {L M : Set ℝ} {x y p : X}

theorem launch (hx : x ∈ domain s e) (p : X) :
    ∃ q v, q 0 = x ∧ v 0 = p ∧ Clear (domain s e) (field s e) q v ∧
      ∀ r w, r 0 = x → w 0 = p → Clear (domain s e) (field s e) r w →
        ∀ t, q t = r t ∧ v t = w t :=
  ((network s e).patch hx p).launch

/-- The collision singularities do not invalidate the finite speed bound
at fixed endpoints, even when the network can dissociate. -/
theorem speed (hh : 0 < h) (m : Hits (domain s e) (field s e) (x,p) h y) :
    ‖p‖ ≤ (Real.sqrt (‖y‖^2 - h^2 *
      (2 * potential s e x - ∑ i ∈ s, 8 * (e i).ε / 5)) + ‖x‖) / h :=
  m.speed (network s e).work (network s e).floor hh

theorem reversal (hv : WorkOn (domain s e) G V) (hh : 0 < h) (hl : h ∈ closure L)
    (hr : Reversible (Passage.limit (spectrum (domain s e) (field s e) L)) (fun x => V x.val)) :
    ∀ x ∈ domain s e, field s e x = G x :=
  (network s e).test hv hh hl hr

theorem identify (hv : WorkOn (domain s e) G V) (hh : 0 < h) (hl : h ∈ closure L)
    (ho : reports (domain s e) (field s e) L = reports (domain s e) G M) :
    ∀ x ∈ domain s e, field s e x = G x :=
  (network s e).recovers hv hh hl ho

theorem same_schedule (hv : WorkOn (domain s e) G V) (hh : 0 < h) (hl : h ∈ closure L) :
    reports (domain s e) (field s e) L = reports (domain s e) G L ↔
      ∀ x ∈ domain s e, field s e x = G x :=
  (network s e).iff hv hh hl

assert_kernel_only lower
assert_kernel_only system
assert_kernel_only network
assert_kernel_only launch
assert_kernel_only speed
assert_kernel_only reversal
assert_kernel_only identify
assert_kernel_only same_schedule

end TetraStereo.Engine.RingSaddle.Passage.Punctured.LJ
end
