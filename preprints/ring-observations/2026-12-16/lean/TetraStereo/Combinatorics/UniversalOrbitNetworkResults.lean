import TetraStereo.Combinatorics.UniversalOrbitFourthNetworkFork

/-! # Order profiles on any directed comparison graph of signed triene observations -/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Assembly
open HexagonStrip Twist FM Circuit
open scoped InnerProductSpace
open Triple
noncomputable section

namespace Motion.Delay.Fourth.Network
variable {ι : Type} {E : ι → ι → Prop} {P : ι → Prop}

open Algebraic
variable {n : ℕ} (A : Fin n → Fin n → Prop) (B : Fin n → Prop)
  [DecidableRel A] [DecidablePred B]

/-- The solver for order intervals has one common continuous witness.
Failure always has a lower/upper pair as a certificate. Every test retains
the entire directed system and all its pins, including when i = j. -/
theorem common {N : ℕ} (q : 0 < N) (l u : Fin n → ℕ) :
    ((windowsM A B N l u).out.isSome = true ↔
      ∃ m, ObservedPath A B N m ∧ ∀ i, l i ≤ m i ∧ m i ≤ u i) ∧
    ((windowsM A B N l u).out = none ↔ ∃ i j, ∀ m, ObservedPath A B N m →
      l i ≤ m i → u j < m j) := by
  have ok : (windowsM A B N l u).out.isSome = true ↔
      ∃ m, ObservedPath A B N m ∧ ∀ i, l i ≤ m i ∧ m i ≤ u i := by
    simp only [windows_iff A B q,rates_iff q,observed_path_iff q]
  refine ⟨ok,?_⟩
  have no : (windowsM A B N l u).out = none ↔ ¬ (windowsM A B N l u).out.isSome = true := by
    cases (windowsM A B N l u).out <;> simp
  rw [no,ok,paired q (fun i => i) l u]
  push Not
  rfl

/-- The same graph solver classifies exact motion and every positive
exponent. Only the final sharp threshold requires at least one ring. -/
theorem classify [NeZero n] :
    ((leastM A B).out = none ↔ Moves A B) ∧
    (∀ k, (leastM A B).out = some k ↔
      ∀ α : ℝ, 0 < α → (Recovery A B α ↔ α ≤ weight k)) ∧
    (leastM A B).steps = 2*n^4 + 5*n^3 + 5*n^2 + 6*n + 6 := by
  obtain ⟨b,c,s⟩ := solver A B
  refine ⟨b.trans continuous_motion.symm,fun k => ?_,s⟩
  rw [c]
  constructor
  · rintro ⟨v,g⟩ α a
    rw [recovery_iff,holder_iff a,permits_min v g]
  intro f
  have eq (r : ℕ) : Cap A B r ↔ weight r ≤ weight k := by
    rw [← permits_weight,← holder_iff (pos r),← recovery_iff,f _ (pos r)]
  exact ⟨(eq k).mpr le_rfl,fun r v => le_of_not_gt (fun h => (falling h).not_ge ((eq r).mp v))⟩

/-- One scan of the tables decides realizability of the entire order vector. -/
theorem local_to_global {N : ℕ} (q : 0 < N) (m : Fin n → ℕ) :
    ((ordersM A B N m).out = true ↔ ObservedPath A B N m) ∧
    ((ordersM A B N m).out = true ↔
      ∃ x y : Fin n → Jet ℚ N, Jets A B x y ∧ ∀ i, jetOrd (x i) = m i) ∧
    (ordersM A B N m).steps = 2*n^2 + 2*n + 3 := by
  obtain ⟨_,b,s⟩ := orders_spec A B q m
  exact ⟨b.trans (continuous_iff_jet q m).symm,b,s⟩

/-- The extrema at the different rings do not require competing witnesses.
One continuous curve and one jet attain all sharp orders simultaneously. -/
theorem simultaneous (h : Isolated A B) :
    ∃ m, IsLeast {v | ObservedPath A B (3*4^n) v} m ∧
      (∃ x y : Fin n → Jet ℚ (3*4^n), Jets A B x y ∧ ∀ i, jetOrd (x i) = m i) ∧
      ∀ i α, 0 < α → (AtBound A B i α ↔ α * ((3*4^n:ℕ):ℝ) ≤ (m i : ℝ)) := by
  let N := 3*4^n
  have t : 0 < N := by unfold N; positivity
  have r : (0:ℝ) < N := by exact_mod_cast t
  have cap : Cap A B n := by
    simpa only [Fintype.card_fin] using bounded_size.mp (isolated_iff.mp h)
  let g := labels A B n
  have ok : Height A B g := valid A B n
  have top : ∀ i, AtMost A B i (g i) :=
    fun i f u => greatest A B n u (cap f u) i
  obtain ⟨x,y,f,e⟩ := scaled_levels (dvd_refl N) ok (cap _ ok)
  let m (i : Fin n) := jetOrd (x i)
  refine ⟨m,⟨(continuous_iff_jet t m).mpr ⟨x,y,f,fun _ => rfl⟩,?_⟩,⟨x,y,f,fun _ => rfl⟩,?_⟩
  · intro v b i
    obtain ⟨u,w,a,z⟩ := (continuous_iff_jet t v).mp b
    have j := (vertex_sufficient (top i)).2 N u w a
    rw [z,← e i] at j
    exact_mod_cast j
  intro i α p
  rw [at_bound_iff i p,at_permits_min (top i) (fun _ c => c g ok)]
  change _ ↔ α * (N:ℝ) ≤ (jetOrd (x i):ℝ)
  rw [e i,mul_le_mul_iff_left₀ r]

end Motion.Delay.Fourth.Network

assert_kernel_only Motion.Delay.Fourth.Network.simultaneous
assert_kernel_only Motion.Delay.Fourth.Network.common
assert_kernel_only Motion.Delay.Fourth.Network.classify
assert_kernel_only Motion.Delay.Fourth.Network.local_to_global
assert_kernel_only Motion.Delay.Fourth.Network.graded_motion
assert_kernel_only Motion.Delay.Fourth.Network.orientable
assert_kernel_only Motion.Delay.Fourth.Network.isolated_walk
assert_kernel_only Motion.Delay.Fourth.Network.isolation_test
assert_kernel_only Motion.Delay.Fourth.Network.threshold_conflict
assert_kernel_only Motion.Delay.Fourth.Network.circular_range
assert_kernel_only Motion.Delay.Fourth.Network.circular_free
assert_kernel_only Motion.Delay.Fourth.Network.Cycle.local_only
assert_kernel_only Motion.Delay.Fourth.Network.six
assert_kernel_only Motion.Delay.Fourth.Network.six_paths
assert_kernel_only Motion.Delay.Fourth.Network.exact_readings
assert_kernel_only Motion.Delay.Fourth.Network.local_jets
assert_kernel_only Motion.Delay.Fourth.Network.rates_iff
assert_kernel_only Motion.Delay.Fourth.Network.continuous_iff_jet
assert_kernel_only Motion.Delay.Fourth.Network.criterion
assert_kernel_only Motion.Delay.Fourth.Network.universal_length_iff
assert_kernel_only Motion.Delay.Fourth.Network.smallest
assert_kernel_only Motion.Delay.Fourth.Network.vertices
assert_kernel_only Motion.Delay.Fourth.Network.decide_spec
assert_kernel_only Motion.Delay.Fourth.Network.paired
assert_kernel_only Motion.Delay.Fourth.Network.windows_spec
assert_kernel_only Motion.Delay.Fourth.Network.explain_spec
assert_kernel_only Motion.Delay.Fourth.Network.Fork.separate
assert_kernel_only Motion.Delay.Fourth.Network.Fork.incompatible
assert_kernel_only Motion.Delay.Fourth.Network.Fork.report
assert_kernel_only Chain.connected
assert_kernel_only Chain.valence
assert_kernel_only Chain.clearance
assert_kernel_only Chain.observed_eq
assert_kernel_only Motion.Delay.Fourth.Algebraic.Series.observed
assert_kernel_only Motion.Delay.Fourth.Algebraic.Series.analytic_iff_jet
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Assembly
