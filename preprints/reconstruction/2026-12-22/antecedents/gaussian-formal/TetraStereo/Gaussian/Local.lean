import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Order.ModularLattice
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reconstruction at one prime, §§1–2 and 4

Work in the lattice of closed subspaces of the unit lattice. Only finite relative
dimensions are needed. The hypotheses below are the interval forms of the local
laws. In particular the valuation identity is required only with one operand
containing the depth lattice. No convergence of the *untruncated* fibres is assumed.
-/

noncomputable section
open Filter Topology
namespace Gaussian.Local

variable {α β : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β]

/-- `d n` is πⁿL and `r n A` is rel(A,πⁿL). The last three fields express
D5 on bounded intervals, T8 order determination and T9 lifting. -/
structure Tower (α : Type*) [Lattice α] [BoundedOrder α] where
  d : ℕ → α
  r : ℕ → α → ℝ
  pi : α → α
  d_zero : d 0 = ⊤
  d_succ : ∀ n, d (n + 1) = pi (d n)
  pi_le : ∀ A, pi A ≤ A
  pi_sup : ∀ A B, pi (A ⊔ B) = pi A ⊔ pi B
  pi_range : ∀ A, A ≤ d 1 → ∃ B, pi B = A
  shift : ∀ n A, r (n + 1) (pi A) = r n A
  mono : ∀ n, Monotone (r n)
  null : ∀ n, r n (d n) = 0
  thick : ∀ n A, r n (A ⊔ d n) = r n A
  strict : ∀ n A B, d n ≤ A → A ≤ B → r n B ≤ r n A → B ≤ A
  modular : ∀ n A B, d n ≤ B → r n (A ⊔ B) + r n (A ⊓ B) = r n A + r n B
  split : ∀ m n A, m ≤ n → r n (A ⊔ d m) = r m A + r n (d m)
  descending : ∀ m (A : ℕ → α), Antitone A → (∀ i, d m ≤ A i) →
    ∃ B, IsGLB (Set.range A) B ∧ Tendsto (fun i => r m (A i)) atTop (𝓝 (r m B))
  separate : ∀ A B, (∀ m, A ≤ B ⊔ d m) → A ≤ B
  lift : ∀ B : ℕ → α, (∀ m, d m ≤ B m) → (∀ m, B m = B (m + 1) ⊔ d m) →
    ∃ A, ∀ m, A ⊔ d m = B m

namespace Tower
variable (X : Tower α)

def Pure (P : α) : Prop := P ⊓ X.d 1 = X.pi P

theorem depth_anti : Antitone X.d :=
  antitone_nat_of_succ_le fun n => by rw [X.d_succ]; exact X.pi_le _

theorem r_zero (A : α) : X.r 0 A = 0 := by
  rw [← X.thick 0 A, sup_eq_right.mpr (by rw [X.d_zero]; exact le_top), X.null]

theorem pi_mono : Monotone X.pi := by
  intro A B h
  exact sup_eq_right.mp ((X.pi_sup A B).symm.trans (congrArg X.pi (sup_eq_right.mpr h)))

theorem pi_top : X.pi ⊤ = X.d 1 := by
  rw [X.d_succ 0, X.d_zero]

/-- Cancellation on closed spaces follows from T8 and the shifted rank law. -/
theorem cancel {A B : α} (h : X.pi A ≤ X.pi B) : A ≤ B := by
  apply X.separate
  intro m
  refine (le_sup_left.trans le_sup_left).trans (X.strict m (B ⊔ X.d m) ((A ⊔ B) ⊔ X.d m)
    le_sup_right (sup_le_sup_right le_sup_right _) ?_)
  rw [X.thick, X.thick, ← X.shift m (A ⊔ B), X.pi_sup, sup_eq_right.mpr h, X.shift]

theorem decompose (A : α) {m n : ℕ} (h : m ≤ n) :
    X.r n A = X.r m A + X.r n (A ⊓ X.d m) := by
  have e := X.modular n A (X.d m) (X.depth_anti h)
  rw [X.split m n A h] at e
  linarith

theorem pure_rank {P : α} (hP : X.Pure P) (n : ℕ) : X.r n P = n * X.r 1 P := by
  induction n with
  | zero => simp [X.r_zero]
  | succ n ih =>
    rw [X.decompose P (Nat.succ_pos n), hP, X.shift, ih, Nat.cast_succ]
    ring

theorem pure_top : X.Pure ⊤ := by simp [Pure, X.pi_top]

theorem pure_bot : X.Pure ⊥ := by
  simp [Pure, le_bot_iff.mp (X.pi_le ⊥)]

/-- For each fixed depth the decreasing approximants converge. Compatibility
across depths is deduced from D2 and strictness, then T9 supplies a single lift. -/
theorem lift_descending (A : ℕ → α) (ha : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ (∀ D, (∀ n, D ≤ A n) → D ≤ B) ∧
      ∀ m, Tendsto (fun n => X.r m (A n)) atTop (𝓝 (X.r m B)) := by
  choose b hb lim using fun m => X.descending m (fun n => A n ⊔ X.d m)
    (fun _ _ hij => sup_le_sup_right (ha hij) _) (fun _ => le_sup_right)
  have below (m n : ℕ) := (hb m).1 (Set.mem_range_self n)
  have above (m : ℕ) : X.d m ≤ b m := by
    apply (hb m).2
    rintro _ ⟨i, rfl⟩
    exact le_sup_right
  have compat (m : ℕ) : b m = b (m + 1) ⊔ X.d m := by
    have h : b (m + 1) ≤ b m := by
      apply (hb m).2
      rintro _ ⟨i, rfl⟩
      exact (below (m + 1) i).trans (sup_le_sup_left (X.depth_anti (Nat.le_succ m)) _)
    refine le_antisymm (X.strict m _ _ le_sup_right (sup_le h (above m)) ?_)
      (sup_le h (above m))
    rw [X.thick]
    let c := X.r (m + 1) (b (m + 1) ⊓ X.d m)
    have l₁ := (lim m).add (tendsto_const_nhds (x := c))
    have l₂ : Tendsto (fun n => X.r (m + 1) (A n ⊔ X.d (m + 1))) atTop
        (𝓝 (X.r (m + 1) (b (m + 1)))) := lim (m + 1)
    have hl := le_of_tendsto_of_tendsto l₁ l₂ (Eventually.of_forall fun i => by
      dsimp only [c]
      rw [X.decompose (A i ⊔ X.d (m + 1)) (Nat.le_succ m)]
      apply add_le_add
      · rw [← X.thick m (A i ⊔ X.d (m + 1)), sup_assoc,
          sup_eq_right.mpr (X.depth_anti (Nat.le_succ m))]
      · exact X.mono _ (inf_le_inf_right _ (below (m + 1) i)))
    rw [X.decompose (b (m + 1)) (Nat.le_succ m)] at hl
    exact le_of_add_le_add_right hl
  obtain ⟨B, hB⟩ := X.lift b above compat
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    apply X.separate
    intro m
    exact le_sup_left.trans ((hB m).le.trans (below m i))
  · intro D hD
    apply X.separate
    intro m
    rw [hB]
    apply (hb m).2
    rintro _ ⟨i, rfl⟩
    exact (hD i).trans le_sup_left
  · intro m
    simpa only [← hB m, X.thick] using lim m

end Tower

/-- Integral linear map between two arities, with inverse image restricted to L.
The last field is D3 for the quotient by a lattice of depth at most n. -/
structure MatrixMap (X : Tower α) (Y : Tower β) where
  push : α → β
  pull : β → α
  gc : GaloisConnection push pull
  commute : ∀ A, push (X.pi A) = Y.pi (push A)
  quotient : ∀ n A B, Y.d n ≤ B →
    Y.r n (push A ⊔ B) - Y.r n B = X.r n A - X.r n (A ⊓ pull B)

namespace MatrixMap
variable {X : Tower α} {Y : Tower β} (u : MatrixMap X Y)

def fibre (P : α) (Q : β) (n : ℕ) := P ⊓ u.pull (Q ⊔ Y.d n)

def cost (P : α) (Q : β) (n : ℕ) := Y.r n (u.push P ⊔ Q) - Y.r n Q

theorem cost_eq (P : α) (Q : β) (n : ℕ) :
    u.cost P Q n = X.r n P - X.r n (u.fibre P Q n) := by
  simpa only [cost, fibre, ← sup_assoc, Y.thick] using
    u.quotient n P (Q ⊔ Y.d n) le_sup_right

theorem fibre_anti (P : α) (Q : β) : Antitone (u.fibre P Q) :=
  fun _ _ hij => inf_le_inf_left _ (u.gc.monotone_u (sup_le_sup_left (Y.depth_anti hij) _))

theorem fibre_limit (P : α) (Q : β) (m : ℕ) :
    Tendsto (fun n => X.r m (u.fibre P Q n)) atTop (𝓝 (X.r m (P ⊓ u.pull Q))) := by
  obtain ⟨B, below, above, hlim⟩ := X.lift_descending _ (u.fibre_anti P Q)
  have e : B = P ⊓ u.pull Q := by
    refine le_antisymm (le_inf ((below 0).trans inf_le_left) ((u.gc _ _).mp ?_))
      (above _ fun i => inf_le_inf_left _ (u.gc.monotone_u le_sup_left))
    apply Y.separate
    intro n
    exact (u.gc _ _).mpr ((below n).trans inf_le_right)
  rw [← e]
  exact hlim m

variable [IsModularLattice β]

/-- The crucial identity of §2. The reverse inclusion uses cancellation on
closed spaces. The forward reduction uses modularity in the target. -/
theorem fibre_step {P : α} {Q : β} (hP : X.Pure P) (hQ : Y.Pure Q) (n : ℕ) :
    u.fibre P Q (n + 1) ⊓ X.d 1 = X.pi (u.fibre P Q n) := by
  have le_one (B : β) : Y.pi B ≤ Y.d 1 := Y.pi_top ▸ Y.pi_mono (show B ≤ ⊤ from le_top)
  apply le_antisymm
  · obtain ⟨B, hb⟩ := X.pi_range (u.fibre P Q (n + 1) ⊓ X.d 1) inf_le_right
    rw [← hb]
    apply X.pi_mono
    apply le_inf
    · apply X.cancel
      rw [hb, ← hP]
      exact inf_le_inf_right _ inf_le_left
    · apply (u.gc _ _).mp
      apply Y.cancel
      have hi : u.push (X.pi B) ≤ Q ⊔ Y.d (n + 1) :=
        (u.gc _ _).mpr (by rw [hb]; exact inf_le_left.trans inf_le_right)
      rw [u.commute, Y.d_succ] at hi
      have hm := le_inf hi (le_one (u.push B))
      rw [sup_comm, sup_inf_assoc_of_le _ (le_one (Y.d n)), hQ, sup_comm, ← Y.pi_sup] at hm
      exact hm
  · refine le_inf (le_inf ((X.pi_le _).trans inf_le_left) ((u.gc _ _).mp ?_))
      (X.pi_top ▸ X.pi_mono le_top)
    rw [u.commute, Y.d_succ]
    have hi : u.push (u.fibre P Q n) ≤ Q ⊔ Y.d n := (u.gc _ _).mpr inf_le_right
    have hm := Y.pi_mono hi
    rw [Y.pi_sup] at hm
    exact hm.trans (sup_le_sup_right (Y.pi_le Q) _)

/-- Equation (3). -/
theorem recurrence {P : α} {Q : β} (hP : X.Pure P) (hQ : Y.Pure Q) (n : ℕ) :
    u.cost P Q (n + 1) - u.cost P Q n = X.r 1 P - X.r 1 (u.fibre P Q (n + 1)) := by
  rw [u.cost_eq, u.cost_eq, X.decompose P (Nat.succ_pos n),
    X.decompose (u.fibre P Q (n + 1)) (Nat.succ_pos n), hP, u.fibre_step hP hQ,
    X.shift, X.shift]
  ring

theorem increasing_increments {P : α} {Q : β} (hP : X.Pure P) (hQ : Y.Pure Q) :
    Monotone (fun n => u.cost P Q (n + 1) - u.cost P Q n) := by
  intro i j hij
  dsimp only
  rw [u.recurrence hP hQ, u.recurrence hP hQ]
  exact sub_le_sub_left (X.mono _ (u.fibre_anti _ _ (Nat.succ_le_succ hij))) _

theorem increment_limit {P : α} {Q : β} (hP : X.Pure P) (hQ : Y.Pure Q) :
    Tendsto (fun n => u.cost P Q (n + 1) - u.cost P Q n) atTop
      (𝓝 (X.r 1 P - X.r 1 (P ⊓ u.pull Q))) := by
  simp_rw [u.recurrence hP hQ]
  exact tendsto_const_nhds.sub ((u.fibre_limit P Q 1).comp (tendsto_add_atTop_nat 1))

/-- Equation (2), first on the integers. Specialization identifies P ⊓ u⁻¹Q
with the specialized global intersection by (A4). -/
theorem slope {P : α} {Q : β} (hP : X.Pure P) (hQ : Y.Pure Q) :
    Tendsto (fun n : ℕ => u.cost P Q n / n) atTop
      (𝓝 (X.r 1 P - X.r 1 (P ⊓ u.pull Q))) := by
  apply (u.increment_limit hP hQ).cesaro.congr'
  filter_upwards with n
  rw [Finset.sum_range_sub, div_eq_inv_mul]
  simp [cost, Y.r_zero]

end MatrixMap

#print axioms Tower.lift_descending
#print axioms MatrixMap.recurrence
#print axioms MatrixMap.slope

/-- Squeeze using the two adjacent integer depths. -/
theorem interpolate {a : ℕ → ℝ} {c : ℝ}
    (lim : Tendsto (fun n : ℕ => a n / n) atTop (𝓝 c))
    (b : ℝ → ℝ) (hb : Monotone b) (hi : ∀ n : ℕ, b n = a n) :
    Tendsto (fun x : ℝ => b x / x) atTop (𝓝 c) := by
  have via (f : ℝ → ℕ) (hf : Tendsto f atTop atTop)
      (hfx : Tendsto (fun x => (f x : ℝ) / x) atTop (𝓝 1)) :
      Tendsto (fun x => b (f x) / x) atTop (𝓝 c) := by
    have h := (lim.comp hf).mul hfx
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hf.eventually (eventually_gt_atTop 0)] with x hx
    dsimp only [Function.comp_apply]
    rw [hi, ← mul_div_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hx.ne')]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (via _ tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop)
    (via _ tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop)
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_le_div_of_nonneg_right (hb (Nat.floor_le hx)) hx
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_le_div_of_nonneg_right (hb (Nat.le_ceil _)) hx

namespace Tower
variable (X : Tower α)

/-- Inverse multiplication restricted to the unit lattice. -/
def divide (A : α) := (X.pi_range (A ⊓ X.d 1) inf_le_right).choose

theorem pi_divide (A : α) : X.pi (X.divide A) = A ⊓ X.d 1 :=
  (X.pi_range (A ⊓ X.d 1) inf_le_right).choose_spec

def saturation (A : α) : ℕ → α
  | 0 => A
  | m + 1 => X.divide (saturation A m)

theorem sat_le {A R : α} (h : A ≤ R) (hr : X.Pure R) (m : ℕ) :
    X.saturation A m ≤ R := by
  induction m with
  | zero => exact h
  | succ m ih =>
    apply X.cancel
    rw [saturation, X.pi_divide, ← hr]
    exact inf_le_inf_right _ ih

theorem sat_rank (A : α) (m j : ℕ) :
    X.r j (X.saturation A m) = X.r (m + j) A - X.r m A := by
  induction m generalizing j with
  | zero => simp [saturation, X.r_zero]
  | succ m ih =>
    have e := X.decompose (X.saturation A m) (Nat.succ_pos j)
    rw [← X.pi_divide, X.shift, ih (j + 1), ih 1] at e
    rw [saturation, Nat.succ_add, ← Nat.add_succ]
    linarith

theorem sat_limit {A : α} {c : ℝ}
    (h : Tendsto (fun n => X.r (n + 1) A - X.r n A) atTop (𝓝 c)) (j : ℕ) :
    Tendsto (fun m => X.r j (X.saturation A m)) atTop (𝓝 (j * c)) := by
  simp_rw [X.sat_rank]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    apply (ih.add (h.comp (tendsto_add_atTop_nat j))).congr'
    filter_upwards with m
    dsimp only [Function.comp_apply]
    rw [← Nat.add_assoc]
    ring

/-- The increasing saturation determines the *least* pure over-space.
The numerical inclusion criterion uses strictness only after truncation. -/
theorem least_pure {A R : α} (h : A ≤ R) (hr : X.Pure R)
    (lim : Tendsto (fun n => X.r (n + 1) A - X.r n A) atTop (𝓝 (X.r 1 R))) :
    IsLeast {B | A ≤ B ∧ X.Pure B} R := by
  refine ⟨⟨h, hr⟩, ?_⟩
  intro B hB
  apply X.separate
  intro j
  have e : X.r j R ≤ X.r j ((R ⊔ X.d j) ⊓ (B ⊔ X.d j)) := by
    rw [X.pure_rank hr]
    apply le_of_tendsto (X.sat_limit lim j)
    filter_upwards with m
    exact X.mono _ (le_inf ((X.sat_le h hr m).trans le_sup_left)
      ((X.sat_le hB.1 hB.2 m).trans le_sup_left))
  have he := X.strict j ((R ⊔ X.d j) ⊓ (B ⊔ X.d j)) (R ⊔ X.d j)
    (le_inf le_sup_right le_sup_right) inf_le_left ((X.thick j R).le.trans e)
  exact le_sup_left.trans (he.trans inf_le_right)

theorem r_bot (n : ℕ) : X.r n ⊥ = 0 := by
  rw [← X.thick n ⊥, bot_sup_eq, X.null]

end Tower

namespace MatrixMap
variable {X : Tower α} {Y : Tower β} (u : MatrixMap X Y)

theorem depth_push (n : ℕ) : u.push (X.d n) ≤ Y.d n := by
  induction n with
  | zero => rw [Y.d_zero]; exact le_top
  | succ n ih => rw [X.d_succ, u.commute, Y.d_succ]; exact Y.pi_mono ih

theorem cost_bot (P : α) (n : ℕ) : u.cost P ⊥ n = Y.r n (u.push P) := by
  simp [cost, Y.r_bot]

variable [IsModularLattice β]

/-- Equation (2) for real depths, given the monotone real extension of the
relative dimension and its agreement with the integral-depth data. -/
theorem real_slope {P : α} {Q : β} (hP : X.Pure P) (hQ : Y.Pure Q)
    (b : ℝ → ℝ) (hb : Monotone b) (hi : ∀ n : ℕ, b n = u.cost P Q n) :
    Tendsto (fun x : ℝ => b x / x) atTop (𝓝 (X.r 1 P - X.r 1 (P ⊓ u.pull Q))) :=
  interpolate (u.slope hP hQ) b hb hi

/-- §4.2. The two hypotheses on R besides purity are (A4) containment
and global rank-nullity transported by (A4). -/
theorem image_recovery {P : α} {R : β} (hp : X.Pure P) (hr : Y.Pure R)
    (hi : u.push P ≤ R) (hn : Y.r 1 R = X.r 1 P - X.r 1 (P ⊓ u.pull ⊥)) :
    IsLeast {B | u.push P ≤ B ∧ Y.Pure B} R := by
  apply Y.least_pure hi hr
  rw [hn]
  simpa only [u.cost_bot] using u.increment_limit hp Y.pure_bot

end MatrixMap

#print axioms MatrixMap.real_slope
#print axioms MatrixMap.image_recovery

namespace Tower
variable (X : Tower α)

def trunc (P : α) (n : ℕ) := P ⊔ X.d n

def rel (n : ℕ) (A B : α) := X.r n (A ⊔ B) - X.r n B

def delta (n : ℕ) (A B : α) := X.rel n A B + X.rel n B A

theorem rel_nonneg (n : ℕ) (A B : α) : 0 ≤ X.rel n A B :=
  sub_nonneg.mpr (X.mono n le_sup_right)

theorem rel_mono (n : ℕ) {A A' : α} (h : A ≤ A') (B : α) :
    X.rel n A B ≤ X.rel n A' B :=
  sub_le_sub (X.mono n (sup_le_sup_right h _)) le_rfl

theorem rel_thick (n : ℕ) (A B : α) : X.rel n A (B ⊔ X.d n) = X.rel n A B := by
  rw [rel, ← sup_assoc, X.thick, X.thick, rel]

theorem rel_inf (n : ℕ) (A B : α) (h : X.d n ≤ B) :
    X.rel n A B = X.r n A - X.r n (A ⊓ B) := by
  unfold rel
  linarith [X.modular n A B h]

theorem rel_anti (n : ℕ) (A : α) {B B' : α} (h : B ≤ B') :
    X.rel n A B' ≤ X.rel n A B := by
  rw [← X.rel_thick n A B', ← X.rel_thick n A B,
    X.rel_inf _ _ _ le_sup_right, X.rel_inf _ _ _ le_sup_right]
  exact sub_le_sub_left (X.mono _ (inf_le_inf_left _ (sup_le_sup_right h _))) _

theorem triangle (n : ℕ) (A B C : α) : X.rel n A C ≤ X.rel n A B + X.rel n B C := by
  have h := X.rel_anti n A (show B ≤ B ⊔ C from le_sup_left)
  unfold rel at *
  linarith [X.mono n (sup_le_sup_left (show C ≤ B ⊔ C from le_sup_right) A)]

theorem rel_sup (n : ℕ) (A B C : α) :
    X.rel n (A ⊔ C) (B ⊔ C) ≤ X.rel n A B := by
  apply le_trans _ (X.rel_anti n A (show B ≤ B ⊔ C from le_sup_left))
  rw [rel, sup_assoc, sup_eq_right.mpr (show C ≤ B ⊔ C from le_sup_right), rel]

theorem rel_meet (n : ℕ) (A B C : α) (hb : X.d n ≤ B) (hc : X.d n ≤ C) :
    X.rel n (A ⊓ C) (B ⊓ C) ≤ X.rel n A B := by
  apply le_trans _ (X.rel_mono n (show A ⊓ C ≤ A from inf_le_left) B)
  rw [X.rel_inf _ _ _ (le_inf hb hc), X.rel_inf _ _ _ hb,
    ← inf_assoc, inf_right_comm (A ⊓ C) B C, inf_assoc A C C, inf_idem]

theorem delta_nonneg (n : ℕ) (A B : α) : 0 ≤ X.delta n A B :=
  add_nonneg (X.rel_nonneg _ _ _) (X.rel_nonneg _ _ _)

theorem delta_comm (n : ℕ) (A B : α) : X.delta n A B = X.delta n B A := add_comm _ _

theorem delta_le {n : ℕ} {A B : α} (h : A ≤ B) :
    X.delta n A B = X.r n B - X.r n A := by
  simp [delta, rel, sup_eq_right.mpr h, sup_eq_left.mpr h]

theorem delta_triangle (n : ℕ) (A B C : α) :
    X.delta n A C ≤ X.delta n A B + X.delta n B C := by
  unfold delta
  linarith [X.triangle n A B C, X.triangle n C B A]

theorem delta_sup (n : ℕ) (A B C : α) :
    X.delta n (A ⊔ C) (B ⊔ C) ≤ X.delta n A B :=
  add_le_add (X.rel_sup _ _ _ _) (X.rel_sup _ _ _ _)

theorem delta_inf (n : ℕ) (A B C : α) (ha : X.d n ≤ A) (hb : X.d n ≤ B)
    (hc : X.d n ≤ C) : X.delta n (A ⊓ C) (B ⊓ C) ≤ X.delta n A B :=
  add_le_add (X.rel_meet _ _ _ _ hb hc) (X.rel_meet _ _ _ _ ha hc)

theorem delta_trunc (n : ℕ) (A B : α) :
    X.delta n (X.trunc A n) (X.trunc B n) = X.delta n A B := by
  have e (S T : α) : X.rel n (X.trunc S n) (X.trunc T n) = X.rel n S T := by
    unfold trunc
    rw [X.rel_thick, rel, sup_right_comm, X.thick, rel]
  rw [delta, e, e, delta]

theorem trunc_rank (n : ℕ) (A : α) : X.r n (X.trunc A n) = X.r n A := X.thick _ _

theorem trunc_pure {P : α} (hp : X.Pure P) :
    Tendsto (fun n : ℕ => X.r n (X.trunc P n) / n) atTop (𝓝 (X.r 1 P)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [X.trunc_rank, X.pure_rank hp n, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Sublinear error in symmetric relative dimension. -/
def Near (A B : ℕ → α) :=
  Tendsto (fun n => X.delta n (A n) (B n) / n) atTop (𝓝 0)

def Inside (A : ℕ → α) := ∀ n, X.d n ≤ A n

theorem inside_trunc (P : α) : X.Inside (X.trunc P) := fun _ => le_sup_right

variable {X : Tower α} {A B C D : ℕ → α}

theorem Near.symm (h : X.Near A B) : X.Near B A := by
  unfold Near
  simp_rw [X.delta_comm _ (B _) (A _)]
  exact h

theorem Near.dom {Y : Tower β} {E F : ℕ → β} (h : X.Near A B)
    (hle : ∀ n, Y.delta n (E n) (F n) ≤ X.delta n (A n) (B n)) : Y.Near E F := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro n
    exact div_nonneg (Y.delta_nonneg _ _ _) (Nat.cast_nonneg _)
  · intro n
    exact div_le_div_of_nonneg_right (hle n) (Nat.cast_nonneg _)

theorem Near.trans (h : X.Near A B) (k : X.Near B C) : X.Near A C := by
  have lim := Tendsto.add h k
  rw [zero_add] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
  · intro n
    exact div_nonneg (X.delta_nonneg _ _ _) (Nat.cast_nonneg _)
  · intro n
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right (X.delta_triangle _ _ _ _) (Nat.cast_nonneg _)

theorem Near.sup (h : X.Near A B) (k : X.Near C D) :
    X.Near (fun n => A n ⊔ C n) (fun n => B n ⊔ D n) := by
  apply Near.trans (B := fun n => B n ⊔ C n) (h.dom (fun _ => X.delta_sup _ _ _ _))
  apply k.dom
  intro n
  rw [sup_comm (B n), sup_comm (B n)]
  exact X.delta_sup _ _ _ _

theorem Near.inf (h : X.Near A B) (k : X.Near C D) (ha : X.Inside A) (hb : X.Inside B)
    (hc : X.Inside C) (hd : X.Inside D) :
    X.Near (fun n => A n ⊓ C n) (fun n => B n ⊓ D n) := by
  apply Near.trans (B := fun n => B n ⊓ C n)
    (h.dom (fun n => X.delta_inf _ _ _ _ (ha n) (hb n) (hc n)))
  apply k.dom
  intro n
  rw [inf_comm (B n), inf_comm (B n)]
  exact X.delta_inf _ _ _ _ (hc n) (hd n) (hb n)

theorem near_of_le {c : ℝ} (h : ∀ n, A n ≤ B n)
    (ha : Tendsto (fun n : ℕ => X.r n (A n) / n) atTop (𝓝 c))
    (hb : Tendsto (fun n : ℕ => X.r n (B n) / n) atTop (𝓝 c)) : X.Near A B := by
  have h' := hb.sub ha
  rw [sub_self] at h'
  apply h'.congr'
  filter_upwards with n
  rw [← sub_div, X.delta_le (h n)]

end Tower

namespace MatrixMap
variable {X : Tower α} {Y : Tower β} (u : MatrixMap X Y)

def identity (X : Tower α) : MatrixMap X X where
  push := id
  pull := id
  gc := fun _ _ => Iff.rfl
  commute := fun _ => rfl
  quotient := fun n A B h => X.rel_inf n A B h

def image (A : ℕ → α) (n : ℕ) := u.push (A n) ⊔ Y.d n

def preimage (B : ℕ → β) (n : ℕ) := u.pull (B n)

theorem preimage_inside {B : ℕ → β} (h : Y.Inside B) : X.Inside (u.preimage B) :=
  fun n => (u.gc _ _).mp ((u.depth_push n).trans (h n))

theorem rel_push (n : ℕ) (A B : α) : Y.rel n (u.push A) (u.push B) ≤ X.rel n A B := by
  rw [← Y.rel_thick n, ← X.rel_thick n, X.rel_inf _ _ _ le_sup_right, Tower.rel,
    u.quotient _ _ _ le_sup_right]
  apply sub_le_sub_left
  apply X.mono
  apply inf_le_inf_left
  apply (u.gc _ _).mp
  rw [u.gc.l_sup]
  exact sup_le_sup_left (u.depth_push n) _

theorem rel_pull (n : ℕ) (A B : β) (hb : Y.d n ≤ B) :
    X.rel n (u.pull A) (u.pull B) ≤ Y.rel n A B := by
  rw [X.rel_inf _ _ _ ((u.gc _ _).mp ((u.depth_push n).trans hb)),
    ← u.quotient n _ _ hb]
  exact Y.rel_mono _ (u.gc.l_u_le A) _

theorem image_near {A B : ℕ → α} (h : X.Near A B) : Y.Near (u.image A) (u.image B) := by
  apply h.dom
  intro n
  rw [image, image, ← Tower.trunc, ← Tower.trunc, Y.delta_trunc]
  exact add_le_add (u.rel_push _ _ _) (u.rel_push _ _ _)

theorem preimage_near {A B : ℕ → β} (h : Y.Near A B) (ha : Y.Inside A) (hb : Y.Inside B) :
    X.Near (u.preimage A) (u.preimage B) := by
  apply h.dom
  intro n
  exact add_le_add (u.rel_pull _ _ _ (hb n)) (u.rel_pull _ _ _ (ha n))

theorem pure_pull {Q : β} (hq : Y.Pure Q) : X.Pure (u.pull Q) := by
  apply le_antisymm
  · obtain ⟨A, ha⟩ := X.pi_range (u.pull Q ⊓ X.d 1) inf_le_right
    rw [← ha]
    apply X.pi_mono
    apply (u.gc _ _).mp
    apply Y.cancel
    rw [← hq, ← u.commute]
    exact le_inf ((u.gc _ _).mpr (ha.le.trans inf_le_left))
      ((u.gc.monotone_l (ha.le.trans inf_le_right)).trans (u.depth_push 1))
  · exact le_inf (X.pi_le _) (X.pi_top ▸ X.pi_mono le_top)

variable [IsModularLattice β]

theorem image_exact {P : α} {R : β} (hp : X.Pure P) (hr : Y.Pure R)
    (hi : u.push P ≤ R) (hn : Y.r 1 R = X.r 1 P - X.r 1 (P ⊓ u.pull ⊥)) :
    Y.Near (u.image (X.trunc P)) (Y.trunc R) := by
  apply Tower.near_of_le _ _ (Y.trunc_pure hr)
  · intro n
    unfold image Tower.trunc
    rw [u.gc.l_sup]
    exact sup_le (sup_le (hi.trans le_sup_left) ((u.depth_push n).trans le_sup_right))
      le_sup_right
  · rw [hn]
    apply (u.slope hp Y.pure_bot).congr'
    filter_upwards with n
    rw [image, Tower.trunc, u.gc.l_sup, sup_assoc, sup_eq_right.mpr (u.depth_push n),
      Y.thick, u.cost_bot]

theorem preimage_exact {Q : β} (hq : Y.Pure Q) :
    X.Near (u.preimage (Y.trunc Q)) (X.trunc (u.pull Q)) := by
  apply Tower.Near.symm
  refine Tower.near_of_le ?_ (X.trunc_pure (u.pure_pull hq)) ?_
  · intro n
    exact sup_le (u.gc.monotone_u le_sup_left) (u.preimage_inside (Y.inside_trunc Q) n)
  · have lim := (X.trunc_pure X.pure_top).sub (u.slope X.pure_top hq)
    rw [top_inf_eq, sub_sub_cancel] at lim
    apply lim.congr'
    filter_upwards with n
    rw [← sub_div, X.trunc_rank, u.cost_eq, fibre, top_inf_eq, sub_sub_cancel]
    rfl

end MatrixMap

namespace Tower
variable (X : Tower α)

theorem pure_inf {P Q : α} (hp : X.Pure P) (hq : X.Pure Q) : X.Pure (P ⊓ Q) := by
  apply le_antisymm
  · obtain ⟨A, ha⟩ := X.pi_range ((P ⊓ Q) ⊓ X.d 1) inf_le_right
    rw [← ha]
    apply X.pi_mono
    apply le_inf
    · apply X.cancel
      rw [← hp, ha]
      exact inf_le_inf_right _ inf_le_left
    · apply X.cancel
      rw [← hq, ha]
      exact inf_le_inf_right _ inf_le_right
  · exact le_inf (X.pi_le _) (X.pi_top ▸ X.pi_mono le_top)

theorem rank_transfer {A B : ℕ → α} {c : ℝ} (h : X.Near A B)
    (lim : Tendsto (fun n : ℕ => X.r n (B n) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => X.r n (A n) / n) atTop (𝓝 c) := by
  have l₁ := lim.sub h
  have l₂ := lim.add h
  rw [sub_zero] at l₁
  rw [add_zero] at l₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l₁ l₂
  · intro n
    dsimp only
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have e := X.rel_nonneg n (A n) (B n)
    unfold delta rel at *
    linarith [X.mono n (show B n ≤ B n ⊔ A n from le_sup_left)]
  · intro n
    dsimp only
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have e := X.rel_nonneg n (B n) (A n)
    unfold delta rel at *
    linarith [X.mono n (show A n ≤ A n ⊔ B n from le_sup_left)]

variable [IsModularLattice α]

/-- Equation (4). A join of specializations need not be pure. -/
theorem sum_slope {P Q : α} (hp : X.Pure P) (hq : X.Pure Q) :
    Tendsto (fun n : ℕ => X.r n (X.trunc P n ⊔ X.trunc Q n) / n) atTop
      (𝓝 (X.r 1 P + X.r 1 Q - X.r 1 (P ⊓ Q))) := by
  have h := ((MatrixMap.identity X).slope hp hq).add (X.trunc_pure hq)
  change Tendsto (fun n : ℕ => (X.r n (P ⊔ Q) - X.r n Q) / n +
    X.r n (X.trunc Q n) / n) atTop (𝓝 (X.r 1 P - X.r 1 (P ⊓ Q) + X.r 1 Q)) at h
  rw [sub_add_eq_add_sub] at h
  apply h.congr'
  filter_upwards with n
  rw [← add_div, X.trunc_rank, sub_add_cancel]
  have e : X.trunc P n ⊔ X.trunc Q n = (P ⊔ Q) ⊔ X.d n := by
    unfold trunc
    rw [sup_assoc, sup_comm (X.d n), sup_assoc Q, sup_idem, sup_assoc]
  rw [e, X.thick]

theorem inf_exact {P Q : α} (hp : X.Pure P) (hq : X.Pure Q) :
    X.Near (fun n => X.trunc P n ⊓ X.trunc Q n) (X.trunc (P ⊓ Q)) := by
  apply Near.symm
  refine near_of_le ?_ (X.trunc_pure (X.pure_inf hp hq)) ?_
  · intro n
    exact le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)
  · have lim := ((X.trunc_pure hp).add (X.trunc_pure hq)).sub (X.sum_slope hp hq)
    rw [sub_sub_cancel] at lim
    apply lim.congr'
    filter_upwards with n
    rw [← add_div, ← sub_div, ← X.modular n _ _ (X.inside_trunc Q n), add_sub_cancel_left]

end Tower

section Terms
variable {I : Type*} {V : I → Type*} [∀ i, Lattice (V i)] [∀ i, BoundedOrder (V i)]

/-- A finite construction, indexed by arity i, the true specialized space P,
and the *locally evaluated* sequence A. The global-to-local premises at a sum
and an image are exactly purity, containment and the modular/rank-nullity
identities on global dimensions transported via (A4). Leaves include 0 and L.
There is no hypothesis on asymptotic error at any node. -/
inductive Constructs (X : ∀ i, Tower (V i)) : ∀ i, V i → (ℕ → V i) → Prop where
  | input {i P} (hp : (X i).Pure P) : Constructs X i P ((X i).trunc P)
  | join {i P Q R A B} (left : Constructs X i P A) (right : Constructs X i Q B)
      (hr : (X i).Pure R) (hi : P ⊔ Q ≤ R)
      (hd : (X i).r 1 R = (X i).r 1 P + (X i).r 1 Q - (X i).r 1 (P ⊓ Q)) :
      Constructs X i R (fun n => A n ⊔ B n)
  | meet {i P Q A B} (left : Constructs X i P A) (right : Constructs X i Q B) :
      Constructs X i (P ⊓ Q) (fun n => A n ⊓ B n)
  | push {i j P R A} (u : MatrixMap (X i) (X j)) (child : Constructs X i P A)
      (hr : (X j).Pure R) (hi : u.push P ≤ R)
      (hn : (X j).r 1 R = (X i).r 1 P - (X i).r 1 (P ⊓ u.pull ⊥)) :
      Constructs X j R (u.image A)
  | pull {i j Q B} (u : MatrixMap (X i) (X j)) (child : Constructs X j Q B) :
      Constructs X i (u.pull Q) (u.preimage B)

variable [∀ i, IsModularLattice (V i)]
variable {X : ∀ i, Tower (V i)} {i : I} {P : V i} {A : ℕ → V i}

theorem Constructs.error (term : Constructs X i P A) :
    (X i).Pure P ∧ (X i).Inside A ∧ (X i).Near A ((X i).trunc P) := by
  induction term with
  | @input i P hp =>
    refine ⟨hp, (X i).inside_trunc _, ?_⟩
    simp [Tower.Near, Tower.delta, Tower.rel]
  | @join i P Q R A B _ _ hr hi hd l r =>
    refine ⟨hr, fun n => (l.2.1 n).trans le_sup_left, (l.2.2.sup r.2.2).trans ?_⟩
    refine Tower.near_of_le ?_ ?_ ((X i).trunc_pure hr)
    · intro n
      exact sup_le (sup_le_sup_right (le_sup_left.trans hi) _)
        (sup_le_sup_right (le_sup_right.trans hi) _)
    · rw [hd]
      exact (X i).sum_slope l.1 r.1
  | @meet i P Q A B _ _ l r =>
    exact ⟨(X i).pure_inf l.1 r.1, fun n => le_inf (l.2.1 n) (r.2.1 n),
      (l.2.2.inf r.2.2 l.2.1 ((X i).inside_trunc _) r.2.1 ((X i).inside_trunc _)).trans
        ((X i).inf_exact l.1 r.1)⟩
  | push u _ hr hi hn ih =>
    exact ⟨hr, fun _ => le_sup_right, (u.image_near ih.2.2).trans (u.image_exact ih.1 hr hi hn)⟩
  | @pull i j Q B u _ ih =>
    exact ⟨u.pure_pull ih.1, u.preimage_inside ih.2.1,
      (u.preimage_near ih.2.2 ih.2.1 ((X j).inside_trunc _)).trans (u.preimage_exact ih.1)⟩

/-- Equation (8), for all finite typed constructions of all arities. -/
theorem Constructs.rank (term : Constructs X i P A) :
    Tendsto (fun n : ℕ => (X i).r n (A n) / n) atTop (𝓝 ((X i).r 1 P)) :=
  (X i).rank_transfer term.error.2.2 ((X i).trunc_pure term.error.1)

end Terms

#print axioms Tower.sum_slope
#print axioms Constructs.error
#print axioms Constructs.rank

/-- Ambient operations for §4. The shifted ray and its individual summands may
leave the unit lattice, hence a separate ambient lattice E. `D` need only bound
the error after intersection and truncation on the approximating *lattices*.
`admissible` restricts that bound to those lattices. -/
structure RaySpace (X : Tower α) (E : Type*) [Lattice E] where
  emb : α ↪o E
  emb_sup : ∀ A B, emb (A ⊔ B) = emb A ⊔ emb B
  scale : ℝ → α → E
  mono : ∀ {r s A B}, r ≤ s → A ≤ B → scale r A ≤ scale s B
  zero : ∀ A, scale 0 A = emb A
  depth : ∀ m : ℕ, scale (-m) ⊤ = emb (X.d m)
  pure : ∀ {r A}, 0 ≤ r → X.Pure A → scale r A ⊓ emb ⊤ = emb A
  clip : E → α
  clip_eq : ∀ B, emb (clip B) = B ⊓ emb ⊤
  admissible : E → Prop
  D : E → E → ℝ
  contract : ∀ {B C}, admissible B → admissible C → ∀ m,
    X.delta m (clip B) (clip C) ≤ D B C

namespace RaySpace
variable {X : Tower α} {E : Type*} [Lattice E] (S : RaySpace X E)

/-- Shifted finite-step formula from (A4), allowing dummy levels.
The upper endpoint can always be chosen above the cut to be read. -/
def Step (a t : ℝ) (F : ℝ → α) (B : E) : Prop :=
  Antitone F ∧ ∃ M : ℝ, a ≤ M ∧
    (∀ x ≤ M, S.scale (t * (x - a)) (F x) ≤ B) ∧
    ∀ U, (∀ x ≤ M, S.scale (t * (x - a)) (F x) ≤ U) → B ≤ U

def read (m : ℕ) (B : E) := X.trunc (S.clip B) m

variable [IsModularLattice E]

/-- Terms at or below the lower threshold disappear modulo depth m.
The rest lie in a single enlargement of the lower cut. -/
theorem sandwich {a t ε : ℝ} {F : ℝ → α} {B : E} {m : ℕ}
    (ht : 0 < t) (hm : (m : ℝ) ≤ t * ε) (step : S.Step a t F B)
    (pure : X.Pure (F (a - ε))) :
    X.trunc (F a) m ≤ S.read m B ∧ S.read m B ≤ X.trunc (F (a - ε)) m := by
  obtain ⟨anti, M, hM, lower, upper⟩ := step
  constructor
  · apply sup_le_sup_right
    apply S.emb.le_iff_le.mp
    rw [S.clip_eq]
    exact le_inf (by simpa [S.zero] using lower a hM) (S.emb.monotone le_top)
  · let c := t * (M - a)
    have hc : 0 ≤ c := mul_nonneg ht.le (sub_nonneg.mpr hM)
    have hu : B ≤ S.emb (X.d m) ⊔ S.scale c (F (a - ε)) := by
      apply upper
      intro x hx
      by_cases low : x ≤ a - ε
      · apply le_trans _ le_sup_left
        rw [← S.depth]
        apply S.mono _ le_top
        have hx' : x - a ≤ -ε := by linarith
        exact (mul_le_mul_of_nonneg_left hx' ht.le).trans (by rw [mul_neg]; exact neg_le_neg hm)
      · exact (S.mono (mul_le_mul_of_nonneg_left (sub_le_sub hx le_rfl) ht.le)
          (anti (le_of_not_ge low))).trans le_sup_right
    apply sup_le _ le_sup_right
    apply S.emb.le_iff_le.mp
    rw [S.clip_eq, S.emb_sup, sup_comm]
    have h := inf_le_inf_right (S.emb ⊤) hu
    rw [sup_inf_assoc_of_le _ (S.emb.monotone le_top), S.pure hc pure] at h
    exact h

/-- The approximation premise isolates the analytic step. At each fixed t,
finite-step shifted lattices can approximate the ray while preserving two cuts.
No uniformity in t and no recovery limit are assumed. -/
def Approx (a : ℝ) (F : ℝ → α) (ray : ℝ → E) : Prop :=
  ∀ t : ℝ, 0 < t → S.admissible (ray t) ∧
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∃ G B, S.Step a t G B ∧ G a = F a ∧ G (a - ε) = F (a - ε) ∧
        S.admissible B ∧ S.D (ray t) B < η

/-- Equation (7). The ray argument is already shifted by -ta.
Left continuity is only used in the scalar rank of the cut. -/
theorem recover {a : ℝ} {F : ℝ → α} {ray : ℝ → E}
    (pure : ∀ x, X.Pure (F x)) (approx : S.Approx a F ray)
    (left : ∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ X.r 1 (F (a - ε)) - X.r 1 (F a) < η)
    (m : ℕ) (hm : 0 < m) :
    Tendsto (fun t => X.delta m (S.read m (ray t)) (X.trunc (F a) m)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨ε, hε, hsmall⟩ := left (η / 2 / m) (div_pos (half_pos hη) hpos)
  filter_upwards [eventually_ge_atTop ((m : ℝ) / ε)] with t ht
  have ht' := (div_pos hpos hε).trans_le ht
  obtain ⟨hray, h⟩ := approx t ht'
  obtain ⟨G, B, step, ha, he, had, hclose⟩ := h ε hε (η / 2) (half_pos hη)
  have hs := S.sandwich ht' ((div_le_iff₀ hε).mp ht) step (by rw [he]; exact pure _)
  rw [ha, he] at hs
  have h₁ : X.delta m (S.read m (ray t)) (S.read m B) < η / 2 := by
    rw [read, read, X.delta_trunc]
    exact (S.contract hray had m).trans_lt hclose
  have h₂ : X.delta m (S.read m B) (X.trunc (F a) m) < η / 2 := by
    rw [X.delta_comm, X.delta_le hs.1]
    apply lt_of_le_of_lt (sub_le_sub (X.mono m hs.2) le_rfl)
    rw [X.trunc_rank, X.trunc_rank, X.pure_rank (pure _) m, X.pure_rank (pure _) m,
      ← mul_sub, mul_comm]
    exact (lt_div_iff₀ hpos).mp hsmall
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (X.delta_nonneg _ _ _)]
  exact (X.delta_triangle _ _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves η))

end RaySpace

#print axioms RaySpace.sandwich
#print axioms RaySpace.recover

namespace Tower
variable (X : Tower α)

theorem determined {P Q : α} (h : ∀ m : ℕ, 0 < m → X.delta m P Q ≤ 0) : P = Q := by
  have aux (A B : α) (e : ∀ m : ℕ, 0 < m → X.delta m A B ≤ 0) : A ≤ B := by
    apply X.separate
    intro m
    by_cases hm : m = 0
    · simp [hm, X.d_zero]
    have hrel : X.rel m A (B ⊔ X.d m) ≤ 0 := by
      rw [X.rel_thick]
      exact (le_add_of_nonneg_right (X.rel_nonneg m B A)).trans (e m (Nat.pos_of_ne_zero hm))
    exact le_sup_left.trans (X.strict m _ _ le_sup_right le_sup_right (sub_nonpos.mp hrel))
  exact le_antisymm (aux P Q h) (aux Q P (by intro m hm; rw [X.delta_comm]; exact h m hm))

/-- The distance-to-zero formulation of (7) determines a single closed space
from the family of marked observations. -/
theorem unique_cut {P Q : α} {data : ℕ → ℝ → α}
    (p : ∀ m, 0 < m → Tendsto (fun t => X.delta m (data m t) (X.trunc P m)) atTop (𝓝 0))
    (q : ∀ m, 0 < m → Tendsto (fun t => X.delta m (data m t) (X.trunc Q m)) atTop (𝓝 0)) :
    P = Q := by
  apply X.determined
  intro m hm
  have h := (p m hm).add (q m hm)
  rw [zero_add] at h
  refine ge_of_tendsto h (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← X.delta_trunc m P Q, X.delta_comm m (data m t) (X.trunc P m)]
  exact X.delta_triangle _ _ _ _

end Tower

#print axioms Tower.unique_cut

end Gaussian.Local
