import TetraStereo.Combinatorics.LossGridReading

/-! # One finite action for every path on the same alphabet

The sample uses the source chart followed by the actual reference
permutation. This fixes the action even off the saved words. Equality
with another encoding of the target path holds at the readout level.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype Radix FrameRoute GridMetric SignedSelection
noncomputable section
variable {A : Type} [Fintype A] {P Q : ℝ → Setoid A}
    {S : Rules} (h : Output S) (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
    (f : Equiv.Perm A)

def motion (k : ℕ) : SignedOrbit.Perm := lifted (u k) ((c.code A k).act f)

theorem motion_mul (g : Equiv.Perm A) (k : ℕ) :
    motion c u (f*g) k = motion c u f k * motion c u g k := by
  unfold motion
  rw [map_mul,lifted_mul]

theorem motion_one (k : ℕ) : motion c u (1 : Equiv.Perm A) k = 1 := by
  have eq := motion_mul c u (1 : Equiv.Perm A) 1 k
  rw [one_mul] at eq
  exact mul_left_cancel (eq.symm.trans (mul_one _).symm)

theorem motion_scope (k : ℕ) :
    SignedOrbit.Within (Finset.univ.map (u k)) (motion c u f k).val :=
  lift_scope _ _

variable [Nonempty A]
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))

def recode (p : Path P) : Passage.Sample h :=
  ((Classical.choice (exists_code p)).package c u).sample h (fun k => (c.code A k).act f)

theorem recode_stage (p : Path P) (k : ℕ) :
    (recode h c u f p).atStage k = relabel h (motion c u f k) ((sample h c u p).atStage k) := by
  let B := (Classical.choice (exists_code p)).package c u
  change schedule h (u k) ((c.code A k).act f * B.base k) (B.rows.x k) =
    relabel h (motion c u f k) (schedule h (u k) (B.base k) (B.rows.x k))
  unfold schedule mixed motion
  rw [lifted_mul,relabel_mul]

theorem recode_reading (p : Path P) (q : Path Q)
    (same : ∀ a x y, (P a).r x y ↔ (Q a).r (f x) (f y)) :
    readout (recode h c u f p) = reading h c u q :=
  Code.transport (Classical.choice (exists_code p)) (Classical.choice (exists_code q))
    c h u f same (fun _ => 1)

#print axioms motion_mul
#print axioms motion_one
#print axioms motion_scope
#print axioms recode_stage
#print axioms recode_reading
end
end Graviterra.LossGrid
