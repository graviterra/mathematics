import TetraStereo.Gaussian.FiniteRays

/-! Matrix height from one prime. The layers may involve arbitrarily
many incompatible columns. No joint splitting of the input flags or
hypothesis about convergence of matrix heights is used. -/
noncomputable section
open Filter Topology
namespace Gaussian.MatrixHeight
open Local Rays FiniteRays
variable {α β M : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β]
  [Lattice M] {X : Tower α} {Y : Tower β} {v : Index M}
  (u : MatrixMap X Y) (T : Truncation Y v)

/-- P is the specialization of a product of column cuts. R is the
specialization of its global matrix image. The top level of the initial
lattice is b, available from the unit columns. -/
inductive Layers (b : ℝ) : ℝ → β → (ℝ → M) → (ℝ → M) → ℝ → Prop
| base : Layers b b ⊤ (fun t => T.cap (t*b)) (fun t => T.cap (t*b)) (b*T.mass)
| add {s R a c h} (prev : Layers b s R a c h)
    (w : ℝ) (hw : s < w) (P : α) (A : β)
    (hp : X.Pure P) (ha : Y.Pure A) (hi : u.push P ≤ A) (hsub : A ≤ R)
    (hr : Y.r 1 A = X.r 1 P - X.r 1 (P ⊓ u.pull ⊥)) :
    Layers b w A (fun t => scaled T (u.push P) w b t ⊔ a t)
      (fun t => scaled T A w b t ⊔ c t) (h + Y.r 1 A * (w-s))

variable [IsModularLattice β]
theorem increment {P : α} (hp : X.Pure P) {b s w : ℝ} (hs : b ≤ s) (hw : s < w) :
    Tendsto (fun t => inc v (scaled T (u.push P) w b t) (T.cap (t*s)) / t) atTop
      (𝓝 ((X.r 1 P - X.r 1 (P ⊓ u.pull ⊥)) * (w-s))) := by
  have lim := u.real_slope hp Y.pure_bot (T.rank (u.push P)) (T.increasing _)
    (fun n => (T.at_nat _ n).trans (u.cost_bot P n).symm)
  have ht : Tendsto (fun t : ℝ => t * (w-s)) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (sub_pos.mpr hw)).2 tendsto_id
  apply ((lim.comp ht).mul_const (w-s)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t hpos
  unfold scaled
  rw [single T _ (mul_le_mul_of_nonneg_left hs hpos.le)
    (mul_le_mul_of_nonneg_left hw.le hpos.le), Function.comp_apply, ← mul_sub,
    div_mul_eq_div_div, div_mul_cancel₀ _ (sub_pos.mpr hw).ne']

variable {u T}
theorem assemble {b s R a c h} (l : Layers u T b s R a c h) :
    Levels v a c h ∧ b ≤ s ∧
    ∀ t > 0, scaled T R s b t ≤ c t ∧ c t ≤ T.cap (t*s) := by
  induction l with
  | base =>
    refine ⟨.base _ _ (fun _ _ => by rw [T.cap_idx, mul_assoc]), le_rfl, ?_⟩
    exact fun t _ => ⟨(T.bottom _ _).le, le_rfl⟩
  | @add s R a c h _ w hw P A hp ha hi hsub hr ih =>
    obtain ⟨prev,hs,bd⟩ := ih
    refine ⟨?_, hs.trans hw.le, ?_⟩
    · refine .next prev _ _ (fun t => T.cap (t*s)) _ (fun t _ => T.mono _ _ hi)
        (fun t ht => (bd t ht).2) ?_ ?_ ?_
      · intro t ht
        unfold scaled
        rw [T.clip A ha _ _ _ (mul_le_mul_of_nonneg_left hs ht.le)
          (mul_le_mul_of_nonneg_left hw.le ht.le)]
        exact (T.mono _ _ hsub).trans (bd t ht).1
      · intro t ht
        unfold scaled
        have ht' := mul_le_mul_of_nonneg_left hw.le ht.le
        rw [single T _ (mul_le_mul_of_nonneg_left hs ht.le) ht',
          T.pure _ ha _ (sub_nonneg.mpr ht')]
        ring
      · rw [hr]
        exact increment u T hp hs hw
    · intro t ht
      exact ⟨le_sup_left, sup_le (T.ceiling _ _ _
        (mul_le_mul_of_nonneg_left (hs.trans hw.le) ht.le))
        ((bd t ht).2.trans (T.cap_mono (mul_le_mul_of_nonneg_left hw.le ht.le)))⟩

theorem recover {b s R a c h} (l : Layers u T b s R a c h) :
    (∀ t > 0, v.val (a t) ≤ t*h) ∧
      Tendsto (fun t => v.val (a t) / t) atTop (𝓝 h) := by
  obtain ⟨pure,lim⟩ := levels_limit (assemble l).1
  exact ⟨fun t ht => (v.mono (pure t ht).1).trans_eq (pure t ht).2, lim⟩

#print axioms increment
#print axioms recover


/-- Approximation of the two heights. At each finite stage the local index
is the join in a finite product-image diagram. The bounds on the change
of local index are the two directed D3 estimates for the product. -/
structure Approximation (u : MatrixMap X Y) (T : Truncation Y v)
    (J : ℝ) (index : ℝ → ℝ) where
  level : ℕ → ℝ
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  last : ℕ → β
  actual : ℕ → ℝ → M
  pure : ℕ → ℝ → M
  diagram : ∀ n, Layers u T (lower n) (upper n) (last n) (actual n) (pure n) (level n)
  globalLimit : Tendsto level atTop (𝓝 J)
  error : ℕ → ℝ
  vanishes : Tendsto error atTop (𝓝 0)
  d3 : ∀ n t, 0 < t → |index t - v.val (actual n t)| ≤ t * error n

theorem all_heights {J : ℝ} {I : ℝ → ℝ} (A : Approximation u T J I) :
    (∀ t > 0, I t ≤ t*J) ∧ Tendsto (fun t => I t / t) atTop (𝓝 J) := by
  have upper (t : ℝ) (ht : 0 < t) : I t ≤ t*J := by
    have lim := (A.globalLimit.add A.vanishes).const_mul t
    rw [add_zero] at lim
    refine ge_of_tendsto' lim ?_
    intro n
    have le := (recover (A.diagram n)).1 t ht
    have err := (abs_le.mp (A.d3 n t ht)).2
    linarith
  refine ⟨upper, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb
    have lim := A.globalLimit.sub A.vanishes
    rw [sub_zero] at lim
    obtain ⟨n,hn⟩ := ((tendsto_order.1 lim).1 b hb).exists
    have ln := (recover (A.diagram n)).2.sub (tendsto_const_nhds (x := A.error n))
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 ln).1 b hn] with t ht h
    rw [lt_div_iff₀ ht]
    have h' := (lt_div_iff₀ ht).mp (show b + A.error n <
      v.val (A.actual n t) / t from by linarith)
    linarith [(abs_le.mp (A.d3 n t ht)).1]
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [div_lt_iff₀ ht]
    linarith [upper t ht, mul_lt_mul_of_pos_right hb ht]

#print axioms all_heights

