import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefBranchGrid

/-!
# Exactly which lags hide the change on the remote square?

For the changed network, a missed difference would allow a velocity
shift along that difference without moving the endpoint. The projections
of the difference onto both changed modes are nonzero for a suitable
launch position. Thus both oscillator sines vanish. The two frequencies
23r and 47r leave only the grid with spacing π/|r|.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Bipartite

open scoped InnerProductSpace
open Census Real Sum Refocus

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : Stretch} {p q : Weights} {r k c t : ℝ} {L M : Set ℝ}

theorem work (a : Stretch) (w : Weights) :
    Work (field (Y := Y) a w) (Stretch.energy (edge Y) (bonds a w)) :=
  (Stretch.split _ _).work

theorem required_sine (R : Positions Y →L[ℝ] Y) (x : Positions Y) (hx : R x ≠ 0)
    (hk : k ≠ 0) (hne : k^2 ≠ c)
    (hp : ∀ u, R (field a p u) = (-(k^2)) • R u)
    (hq : ∀ u, R (field a q u) = (-c) • R u)
    (he : observation (field (Y := Y) a p) L = observation (field a q) M)
    (ht : t ∈ closure L) : sin (k*t) = 0 := by
  let d := field a p x - field a q x
  have hd : R d ≠ 0 := by
    dsimp only [d]
    rw [map_sub,hp,hq]
    exact sub_ne_zero.mpr (fun e => hne (neg_injective (smul_left_injective ℝ hx e)))
  let D := (innerSL ℝ (R d)).comp R
  have dn : D d ≠ 0 := inner_self_ne_zero.mpr hd
  have f (u : Positions Y) : D (field a p u) = Spring.force k (D u) := by
    simp [D,hp,Spring.force,real_inner_smul_right]
  have reads (v : Positions Y) :
      D (((complete a p).atTime t (x,v)).1) = Spring.position k (D x) (D v) t :=
    ((project D f ((complete a p).run (x,v))).unique (Spring.smooth k)
      (Spring.motion hk (D x) (D v))
      (by simp [Complete.start,Spring.position]) (by simp [Complete.start,Spring.velocity]) t).1
  have h := hidden_force (complete a p) (regular a p) (work a p) (work a q) ht he (x,0) 1
  have same : D (((complete a p).atTime t (x,d)).1) =
      D (((complete a p).atTime t (x,0)).1) := by
    simpa only [one_smul,zero_add,Pi.sub_apply,d] using congrArg (fun z => D z.1) h
  rw [reads,reads,Spring.position,Spring.position,map_zero,zero_div,zero_mul,add_zero,
    add_eq_left] at same
  exact (mul_eq_zero.mp same).resolve_left (div_ne_zero dn hk)

variable [Nontrivial Y]

/-- The competitor's schedule may differ. Every lag in the closure of
the changed network's schedule must still lie on this grid. -/
theorem necessary (hr : r ≠ 0)
    (he : observation (field (Y := Y) a (changed hr)) L =
      observation (field a (original hr)) M) (ht : t ∈ closure L) :
    ∃ m : ℤ, r*t = m*π := by
  obtain ⟨y,hy⟩ := exists_ne (0:Y)
  let x := load (inl 1) y
  have hp : plus x ≠ 0 := by simp [x,plus_apply,gap_apply,load,hy]
  have hm : minus x ≠ 0 := by simp [x,minus_apply,gap_apply,load,hy]
  have f : sin (23*r*t) = 0 := by
    apply required_sine plus x hp (mul_ne_zero (by norm_num) hr)
      (c := (37*r)^2) _ _ _ he ht
    · nlinarith only [sq_pos_of_ne_zero hr]
    · intro u
      rw [plus_force]
      norm_num [changed]
      module
    · intro u
      rw [plus_force]
      norm_num [original]
      module
  have g : sin (47*r*t) = 0 := by
    apply required_sine minus x hm (mul_ne_zero (by norm_num) hr)
      (c := (37*r)^2) _ _ _ he ht
    · nlinarith only [sq_pos_of_ne_zero hr]
    · intro u
      rw [minus_force]
      norm_num [changed]
      module
    · intro u
      rw [minus_force]
      norm_num [original]
      module
  obtain ⟨i,hi⟩ := sin_eq_zero_iff.mp f
  obtain ⟨j,hj⟩ := sin_eq_zero_iff.mp g
  refine ⟨j - 2*i,?_⟩
  push_cast
  linear_combination 2*hi - hj

theorem reports_iff (a : Stretch) (hr : r ≠ 0) (L : Set ℝ) :
    observation (field (Y := Y) a (original hr)) L = observation (field a (changed hr)) L ↔
      ∀ t ∈ L, ∃ m : ℤ, r*t = m*π :=
  ⟨fun e _ ht => necessary hr e.symm (subset_closure ht),fun h => (grid_reports _ _ h).2⟩

theorem travel_iff (a : Stretch) (hr : r ≠ 0) (L : Set ℝ) :
    travel (field (Y := Y) a (original hr)) L = travel (field a (changed hr)) L ↔
      ∀ t ∈ L, ∃ m : ℤ, r*t = m*π := by
  refine ⟨fun e => (reports_iff (Y := Y) a hr L).mp ?_,fun h => (grid_reports _ _ h).1⟩
  unfold observation
  rw [e]

theorem phase_iff (a : Stretch) (hr : r ≠ 0) (t : ℝ) :
    (complete (Y := Y) a (original hr)).atTime t = (complete a (changed hr)).atTime t ↔
      ∃ m : ℤ, r*t = m*π := by
  constructor
  · intro h
    have e := phase_travel (complete (Y := Y) a (original hr)) (complete a (changed hr))
      (regular _ _) (regular _ _) (L := {t}) (by simpa using h)
    exact (reports_iff (Y := Y) a hr {t}).mp (by unfold observation; rw [e]) t rfl
  · rintro ⟨m,hm⟩
    exact grid_phase a hr hm

assert_kernel_only work
assert_kernel_only required_sine
assert_kernel_only necessary
assert_kernel_only reports_iff
assert_kernel_only travel_iff
assert_kernel_only phase_iff

end TetraStereo.Engine.RingSaddle.Passage.Bipartite
end
