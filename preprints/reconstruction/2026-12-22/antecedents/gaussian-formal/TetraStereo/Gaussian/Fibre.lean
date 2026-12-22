import TetraStereo.Gaussian.Depth

/-! The error of a kernel computed with k extra digits, read at precision j,
is exactly the part of the image loss in layers k through k+j-1. -/
noncomputable section
namespace Gaussian.Depth
open Local

variable {α β : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β]
    {X : Tower α} {Y : Tower β}

/-- The saturation error is the loss in a consecutive block of layers. -/
theorem delta_eq_sum {A R : β} (hi : A ≤ R) (hr : Y.Pure R) (k j : ℕ) :
    Y.delta j (Y.saturation A k) R =
      ∑ i ∈ Finset.range j, lost Y A R (k + i) := by
  have h := partial_loss hi hr (k + j)
  rw [Finset.sum_range_add, partial_loss hi hr] at h
  rw [Y.delta_le (Y.sat_le hi hr k), Y.sat_rank, eq_sub_of_add_eq' h]
  unfold cost
  rw [Y.pure_rank hr j, Y.pure_rank hr k, Y.pure_rank hr (k + j), Nat.cast_add]
  ring

/-- The average loss over the final j layers is at most the average over
all k+j layers. The inequality includes either length being zero. -/
theorem window_bound {A R : β} (hi : A ≤ R) (hr : Y.Pure R) (k j : ℕ) :
    ((k : ℝ) + j) * Y.delta j (Y.saturation A k) R ≤ j * cost Y A R (k + j) := by
  have pre := Finset.sum_le_sum (s := Finset.range k)
    (fun i hi' => antitone hi hr (Finset.mem_range.mp hi').le)
  have post := Finset.sum_le_sum (s := Finset.range j)
    (fun i _ => antitone hi hr (Nat.le_add_right k i))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at pre post
  rw [delta_eq_sum hi hr, ← partial_loss hi hr, Finset.sum_range_add]
  linarith only [mul_le_mul_of_nonneg_left pre (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left post (Nat.cast_nonneg (α := ℝ) k)]

variable [IsModularLattice β] (u : MatrixMap X Y) {P : α} {R : β}

/-- Splitting the rank of a finite fibre at depth j leaves the rank
of the shallower fibre, since division removes a digit from both sides. -/
theorem fibre_split {Q : β} (hp : X.Pure P) (hq : Y.Pure Q) (k j : ℕ) :
    X.r (k + j) (u.fibre P Q (k + j)) =
      X.r j (u.fibre P Q (k + j)) + X.r k (u.fibre P Q k) := by
  induction j with
  | zero => simp [X.r_zero]
  | succ j ih =>
    rw [Nat.add_succ, X.decompose _ (Nat.succ_pos (k + j)), X.decompose _ (Nat.succ_pos j),
      u.fibre_step hp hq, X.shift, X.shift, ih, add_assoc]

/-- Exact equality at finite depth between the excess approximate kernel
and the missing part of the saturated image. -/
theorem fibre_eq_delta (hp : X.Pure P) (hr : Y.Pure R) (hi : u.push P ≤ R)
    (rank : Y.r 1 R = X.r 1 P - X.r 1 (P ⊓ u.pull ⊥)) (k j : ℕ) :
    X.rel j (u.fibre P ⊥ (k + j)) (P ⊓ u.pull ⊥) =
      Y.delta j (Y.saturation (u.push P) k) R := by
  have inc : P ⊓ u.pull ⊥ ≤ u.fibre P ⊥ (k + j) :=
    inf_le_inf_left _ (u.gc.monotone_u le_sup_left)
  rw [Tower.rel, sup_eq_left.mpr inc, X.pure_rank (X.pure_inf hp (u.pure_pull Y.pure_bot)) j,
    Y.delta_le (Y.sat_le hi hr k), Y.pure_rank hr j, rank, Y.sat_rank,
    ← u.cost_bot, ← u.cost_bot, u.cost_eq, u.cost_eq, fibre_split u hp Y.pure_bot,
    X.pure_rank hp (k + j), X.pure_rank hp k, Nat.cast_add]
  ring

theorem fibre_eq_sum (hp : X.Pure P) (hr : Y.Pure R) (hi : u.push P ≤ R)
    (rank : Y.r 1 R = X.r 1 P - X.r 1 (P ⊓ u.pull ⊥)) (k j : ℕ) :
    X.rel j (u.fibre P ⊥ (k + j)) (P ⊓ u.pull ⊥) =
      ∑ i ∈ Finset.range j, lost Y (u.push P) R (k + i) :=
  (fibre_eq_delta u hp hr hi rank k j).trans (delta_eq_sum hi hr k j)

/-- A finite T8 budget bounds the excess for every choice of read depth
and extra precision, including windows that grow with k. -/
theorem fibre_bound (hp : X.Pure P) (hr : Y.Pure R) (hi : u.push P ≤ R)
    (rank : Y.r 1 R = X.r 1 P - X.r 1 (P ⊓ u.pull ⊥)) {I : ℝ}
    (t8 : IsLUB (Set.range (cost Y (u.push P) R)) I) (k j : ℕ) :
    ((k : ℝ) + j) * X.rel j (u.fibre P ⊥ (k + j)) (P ⊓ u.pull ⊥) ≤ j * I := by
  rw [fibre_eq_delta u hp hr hi rank]
  exact (window_bound hi hr k j).trans
    (mul_le_mul_of_nonneg_left (t8.1 (Set.mem_range_self _)) (Nat.cast_nonneg j))

#print axioms delta_eq_sum
#print axioms window_bound
#print axioms fibre_split
#print axioms fibre_eq_delta
#print axioms fibre_eq_sum
#print axioms fibre_bound

end Gaussian.Depth
