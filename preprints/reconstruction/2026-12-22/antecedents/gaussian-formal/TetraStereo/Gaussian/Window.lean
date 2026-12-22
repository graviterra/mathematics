import TetraStereo.Gaussian.Depth

/-! Observe only the first residue layer after combining the scaled
input lattices. The bias n at scale n² includes atoms at the cut. -/
noncomputable section
open Filter Topology
namespace Gaussian.Window
open Local

variable {α β E : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β]
  [Lattice E] {X : Tower α} {Y : Tower β}
  (u : MatrixMap X Y) (S : RaySpace Y E)

def Envelope (S : RaySpace Y E) (n m : ℕ) (A U : β) (B : E) : Prop :=
  S.scale n A ≤ B ∧ ∃ c : ℝ, 0 ≤ c ∧ B ≤ S.scale c U ⊔ S.emb (Y.d m)

/-- A finite flag with its reported cut translated to zero. Zero is
included as a dummy level irrespective of the given score values. -/
theorem enclose {F : ℝ → α} {n m : ℕ} (hn : 0 < n) {B : E} {U : β}
    (hU : u.push (F (-((n:ℝ)+m)/(n:ℝ)^2)) ≤ U)
    (anti : Antitone F)
    (step : ∃ M : ℝ, 0 ≤ M ∧
      (∀ x ≤ M, S.scale ((n:ℝ)^2*x+n) (u.push (F x)) ≤ B) ∧
      ∀ W, (∀ x ≤ M, S.scale ((n:ℝ)^2*x+n) (u.push (F x)) ≤ W) → B ≤ W) :
    Envelope S n m (u.push (F 0)) U B := by
  obtain ⟨M, hm, lo, up⟩ := step
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine ⟨by simpa using lo 0 hm, (n:ℝ)^2 * M + n, by positivity, up _ ?_⟩
  intro x hx
  by_cases low : x ≤ -((n:ℝ)+m)/(n:ℝ)^2
  · apply le_trans _ le_sup_right
    rw [← S.depth]
    apply S.mono _ le_top
    linarith [(le_div_iff₀ (sq_pos_of_pos hn')).mp low]
  · exact (S.mono (add_le_add (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) le_rfl)
        ((u.gc.monotone_l (anti (le_of_not_ge low))).trans hU)).trans le_sup_left

def Compatible (S : RaySpace Y E) : Prop :=
  ∀ (n : ℕ) (A : β), S.clip (S.scale n A) = Y.saturation A n

variable [IsModularLattice E]

theorem sandwich {n m : ℕ} {A U : β} {B : E}
    (compat : Compatible S) (h : Envelope S n m A U B) (hu : Y.Pure U) :
    Y.saturation A n ≤ S.read m B ∧ S.read m B ≤ Y.trunc U m := by
  obtain ⟨lo,c,hc,up⟩ := h
  constructor
  · apply le_trans _ le_sup_left
    rw [← compat n A]
    apply S.emb.le_iff_le.mp
    rw [S.clip_eq, S.clip_eq]
    exact inf_le_inf_right _ lo
  · apply sup_le _ le_sup_right
    apply S.emb.le_iff_le.mp
    rw [S.clip_eq, S.emb_sup]
    have he := inf_le_inf_right (S.emb ⊤) up
    rw [sup_comm (S.scale c U), sup_inf_assoc_of_le _ (S.emb.monotone le_top),
      S.pure hc hu, sup_comm] at he
    exact he


theorem window_error {n m : ℕ} {A R U : β} {B : E}
    (compat : Compatible S) (h : Envelope S n m A U B) (hu : Y.Pure U)
    (hr : Y.Pure R) (hi : A ≤ R) (hru : R ≤ U) :
    Y.delta m (S.read m B) R ≤
      Y.delta m (Y.saturation A n) R + m * (Y.r 1 U - Y.r 1 R) := by
  obtain ⟨lo,up⟩ := sandwich S compat h hu
  have small := Y.rel_anti m R lo
  have big := Y.rel_mono m up R
  have hadd : Y.trunc U m ⊔ R = Y.trunc U m :=
    sup_eq_left.mpr (hru.trans le_sup_left)
  have eq : R ⊔ Y.saturation A n = R := sup_eq_left.mpr (Y.sat_le hi hr n)
  rw [Y.delta_le (Y.sat_le hi hr n)]
  unfold Tower.delta Tower.rel at *
  rw [hadd, Y.trunc_rank, Y.pure_rank hu, Y.pure_rank hr] at big
  rw [eq] at small
  rw [Y.pure_rank hr] at small
  rw [Y.pure_rank hr]
  linarith

variable [IsModularLattice β]

theorem recover {P : α} {R : β} (hp : X.Pure P) (hr : Y.Pure R)
    (hi : u.push P ≤ R) (rank : Y.r 1 R = X.r 1 P - X.r 1 (P ⊓ u.pull ⊥))
    (compat : Compatible S) (m : ℕ) (B : ℕ → E) (U : ℕ → β)
    (hu : ∀ n, Y.Pure (U n)) (hrU : ∀ n, R ≤ U n)
    (step : ∀ᶠ n in atTop, Envelope S n m (u.push P) (U n) (B n))
    (left : Tendsto (fun n => Y.r 1 (U n)) atTop (𝓝 (Y.r 1 R))) :
    Tendsto (fun n => Y.delta m (S.read m (B n)) R) atTop (𝓝 0) := by
  have hs := (Depth.fixed_window u hp hr hi rank m).add
    ((left.sub (tendsto_const_nhds (x := Y.r 1 R))).const_mul (m:ℝ))
  rw [sub_self, mul_zero, add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall (fun n => Y.delta_nonneg m _ _)) ?_
  filter_upwards [step] with n hn
  exact window_error S compat hn (hu n) hr hi (hrU n)

#print axioms enclose
#print axioms window_error
#print axioms recover
end Gaussian.Window
