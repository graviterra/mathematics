import TetraStereo.Gaussian.Local
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity

/-! An exact first-layer expansion of the local index. No basis,
discreteness of ranks, or finite-dimensionality is assumed. -/
noncomputable section
open Filter Topology
namespace Gaussian.Depth
open Local

variable {α : Type*} [Lattice α] [BoundedOrder α] (X : Tower α)

def lost (A R : α) (n : ℕ) := X.delta 1 (X.saturation A n) R
def cost (A R : α) (n : ℕ) := X.r n R - X.r n A

theorem sat_increasing (A : α) : Monotone (X.saturation A) := by
  apply monotone_nat_of_le_succ
  intro n
  apply X.cancel
  rw [Tower.saturation, X.pi_divide]
  exact le_inf (X.pi_le _) ((X.pi_mono le_top).trans_eq X.pi_top)

variable {X} {A R : α}

theorem antitone (hi : A ≤ R) (hr : X.Pure R) : Antitone (lost X A R) := by
  intro m n h
  unfold lost
  rw [X.delta_le (X.sat_le hi hr n), X.delta_le (X.sat_le hi hr m)]
  exact sub_le_sub_left (X.mono _ (sat_increasing X A h)) _

theorem partial_loss (hi : A ≤ R) (hr : X.Pure R) (n : ℕ) :
    ∑ k ∈ Finset.range n, lost X A R k = cost X A R n := by
  induction n with
  | zero => simp [cost, X.r_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, lost, X.delta_le (X.sat_le hi hr n), X.sat_rank]
    unfold cost
    rw [X.pure_rank hr n, X.pure_rank hr (n+1), Nat.cast_succ]
    ring

/-- T8 is exactly this supremum for A inside R. Thus finite local
relative dimension equals the sum of all residue-layer errors. -/
theorem disintegrate (hi : A ≤ R) (hr : X.Pure R) {I : ℝ}
    (t8 : IsLUB (Set.range (cost X A R)) I) : HasSum (lost X A R) I := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (f := lost X A R) (fun _ => X.delta_nonneg _ _ _)]
  simp_rw [partial_loss hi hr]
  apply tendsto_atTop_isLUB _ t8
  intro m n h
  rw [← partial_loss hi hr, ← partial_loss hi hr]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ => X.delta_nonneg _ _ _)

theorem bound (hi : A ≤ R) (hr : X.Pure R) {I : ℝ}
    (t8 : IsLUB (Set.range (cost X A R)) I) (n : ℕ) :
    (n+1 : ℝ) * lost X A R n ≤ I := by
  have h := Finset.sum_le_sum (s := Finset.range (n+1))
    (fun k hk => antitone hi hr (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  rw [partial_loss hi hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ] at h
  exact h.trans (t8.1 (Set.mem_range_self _))

#print axioms disintegrate
#print axioms bound

/-- The second coordinate is depth. Different primes need not use
lattices with a common carrier type. -/
theorem all_places {ι : Type*} {V : ι → Type*}
    [∀ i, Lattice (V i)] [∀ i, BoundedOrder (V i)]
    (T : ∀ i, Tower (V i)) (P Q : ∀ i, V i) (w I : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hi : ∀ i, P i ≤ Q i) (hq : ∀ i, (T i).Pure (Q i))
    (t8 : ∀ i, IsLUB (Set.range (cost (T i) (P i) (Q i))) (I i))
    (budget : Summable fun i => w i * I i) :
    HasSum (fun a : ι × ℕ => w a.1 * lost (T a.1) (P a.1) (Q a.1) a.2)
      (∑' i, w i * I i) := by
  let f := fun a : ι × ℕ => w a.1 * lost (T a.1) (P a.1) (Q a.1) a.2
  have hs (i : ι) : HasSum (fun n => f (i,n)) (w i * I i) :=
    (disintegrate (hi i) (hq i) (t8 i)).mul_left (w i)
  have eq : (fun i => ∑' n, f (i,n)) = fun i => w i * I i :=
    funext fun i => (hs i).tsum_eq
  have hf : Summable f := (summable_prod_of_nonneg
      (show 0 ≤ f from fun a => mul_nonneg (hw _) ((T a.1).delta_nonneg _ _ _))).2
    ⟨fun i => (hs i).summable, eq.symm ▸ budget⟩
  have h := hf.hasSum
  rw [hf.tsum_prod, eq] at h
  exact h

/-- Combining before truncating recovers the full image in every fixed
window. No bound on the untruncated arithmetic defect is necessary. -/
theorem fixed_window {β : Type*} [Lattice β] [BoundedOrder β] [IsModularLattice β]
    {Y : Tower β} (u : MatrixMap X Y) {P : α} {Q : β}
    (hp : X.Pure P) (hq : Y.Pure Q) (hi : u.push P ≤ Q)
    (rank : Y.r 1 Q = X.r 1 P - X.r 1 (P ⊓ u.pull ⊥)) (m : ℕ) :
    Tendsto (fun n => Y.delta m (Y.saturation (u.push P) n) Q) atTop (𝓝 0) := by
  have lim : Tendsto (fun n => Y.r (n+1) (u.push P) - Y.r n (u.push P)) atTop
      (𝓝 (Y.r 1 Q)) := by
    rw [rank]
    simpa only [u.cost_bot] using u.increment_limit hp Y.pure_bot
  have h := (Y.sat_limit lim m).const_sub (Y.r m Q)
  rw [← Y.pure_rank hq m, sub_self] at h
  apply h.congr'
  filter_upwards with n
  exact (Y.delta_le (Y.sat_le hi hq n)).symm

#print axioms all_places
#print axioms fixed_window
end Gaussian.Depth
