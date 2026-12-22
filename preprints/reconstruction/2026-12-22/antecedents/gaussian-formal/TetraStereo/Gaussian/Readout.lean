import TetraStereo.Gaussian.Window

/-! A single scalar per scale, and recovery when a construction
uses auxiliary coordinates eliminated by a homogeneous equation. -/
noncomputable section
open Filter Topology
namespace Gaussian.Readout
open Local Window

variable {α β E : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β]
  [Lattice E] {X : Tower α} {Y : Tower β}

theorem scalar {A : ℕ → β} {R : β} {m : ℕ}
    (h : Tendsto (fun n => Y.delta m (A n) R) atTop (𝓝 0)) :
    Tendsto (fun n => Y.r m (A n)) atTop (𝓝 (Y.r m R)) := by
  have hl := h.const_sub (Y.r m R)
  have hu := h.const_add (Y.r m R)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  all_goals
    intro n
    simp only [Tower.delta, Tower.rel, sup_comm R (A n)]
    linarith [Y.mono m (show A n ≤ A n ⊔ R from le_sup_left),
      Y.mono m (show R ≤ A n ⊔ R from le_sup_right)]

def read (Y : Tower β) (S : RaySpace Y E) (B : ℕ → E) (n : ℕ) :=
  Y.r 1 (S.clip (B n))

variable [IsModularLattice β] [IsModularLattice E]
theorem first (u : MatrixMap X Y) (S : RaySpace Y E) {P : α} {R : β}
    (hp : X.Pure P) (hr : Y.Pure R) (hi : u.push P ≤ R)
    (rank : Y.r 1 R = X.r 1 P - X.r 1 (P ⊓ u.pull ⊥))
    (compat : Compatible S) (B : ℕ → E) (U : ℕ → β)
    (hu : ∀ n, Y.Pure (U n)) (hrU : ∀ n, R ≤ U n)
    (step : ∀ᶠ n in atTop, Envelope S n 1 (u.push P) (U n) (B n))
    (left : Tendsto (fun n => Y.r 1 (U n)) atTop (𝓝 (Y.r 1 R))) :
    Tendsto (read Y S B) atTop (𝓝 (Y.r 1 R)) := by
  have h := scalar (recover u S hp hr hi rank compat 1 B U hu hrU step left)
  simpa only [RaySpace.read, Y.trunc_rank, read] using h

/-- For w=(v,f), subtract the measured rank of v from that of w.
The three equalities are ordinary rank-nullity on the global domain,
including the restriction of f to ker(v). -/
theorem eliminate {vw v : ℕ → ℝ} {rw rv p kv kw out : ℝ}
    (joint : Tendsto vw atTop (𝓝 rw)) (equations : Tendsto v atTop (𝓝 rv))
    (hw : rw = p - kw) (hv : rv = p - kv) (hf : out = kv - kw) :
    Tendsto (fun n => vw n - v n) atTop (𝓝 out) := by
  rw [show out = rw - rv by linarith]
  exact joint.sub equations

#print axioms first
#print axioms eliminate
end Gaussian.Readout
