import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefArbitraryOrder
import TetraStereo.Engine.RingRotorRefPositionModes

/-!
# Odd force coefficients from a position jet of arbitrary order

The index m counts orders after the first three.  Positions through m+3
with at most three velocity inputs confine every odd force coefficient
through m+1 to the common invisible space.  The proof works with exact
scaled remainders and leaves one further remainder for a radial test.
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set
open scoped InnerProductSpace Topology ContDiff
open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h : ℝ} {hg : Complete G}
  {A T P H K S : X →L[ℝ] X} {M N : ℝ → X → X}
  {Q R : X × X → X} {m n : ℕ} {D : ℕ → ℝ → X → X}

open scoped PositionCLM

/-- The three overlapping strips of total degree m+3 and the full third jet. -/
def SamePositionsOrder (m : ℕ) (Q R : X × X → X) : Prop :=
  MatchAt 3 Q R ∧ PositionStrips m Q R

omit [FiniteDimensional ℝ X] in
theorem SamePositionsOrder.mono (e : SamePositionsOrder m Q R) (hn : n ≤ m) :
    SamePositionsOrder n Q R :=
  ⟨e.1, fun i hi => e.2.1 i (by omega), fun i hi => e.2.2.1 i (by omega),
    fun i hi => e.2.2.2 i (by omega)⟩

omit [FiniteDimensional ℝ X] in
theorem SamePositionsOrder.seven (e : SamePositionsOrder m Q R) (hm : 4 ≤ m) :
    SamePositions Q R := e.mono hm

omit [FiniteDimensional ℝ X] in
theorem MatchAt.positions_order (e : MatchAt (m+3) Q R)
    (hf : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R) : SamePositionsOrder m Q R := by
  have d := jet_fderiv_eq (n := m+2) e
  have b := jet_fderiv_eq (n := m+1) d
  have c := jet_fderiv_eq (n := m) b
  have f₁ := (contDiff_infty_iff_fderiv.mp hf).2
  have r₁ := (contDiff_infty_iff_fderiv.mp hr).2
  have f₂ := (contDiff_infty_iff_fderiv.mp f₁).2
  have r₂ := (contDiff_infty_iff_fderiv.mp r₁).2
  exact ⟨fun i hi => e i (by omega), MatchAt.strip d f₁ r₁, MatchAt.strip b f₂ r₂,
    MatchAt.strip c (contDiff_infty_iff_fderiv.mp f₂).2 (contDiff_infty_iff_fderiv.mp r₂).2⟩

theorem Refocus.Split.resonance_of_order (r : Split F U A T) (s : Split G V H S)
    (c : Cubic F P A T N) (b : Cubic G K H S M)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, SamePositionsOrder m (posMap r.complete |t|) (posMap s.complete |t|)) :
    resonantSpace A T L = resonantSpace H S L ∧
      ∀ d k e j, Resonance A T L d k → Resonance H S L e j →
        ⟪d,e⟫_ℝ ≠ 0 → ∀ t ∈ L, Real.cos (k*t) = Real.cos (j*t) := by
  refine ⟨r.resonantSpace_of_position_jet s c b af ag hl hn (fun t ht => (hj t ht).1), ?_⟩
  intro d k e j u v hne t ht
  exact (r.axis _ _ u).overlap_of_position_jet (hc := r.complete) (hg := s.complete)
    (s.axis _ _ v) af ag (u.times t ht) hne (fun i hi => (hj t ht).1 i (by omega))

/-- Each step removes a known invisible term and leaves an exact scaled
remainder.  The final remainder needs two fewer position orders than
would be needed to test its entire leading vector. -/
theorem Cubic.order_remainder (c : Cubic F P A T N)
    (r : Split F U A T) (af : AnalyticOnNhd ℝ F univ)
    (hg : Complete G) (ag : AnalyticOnNhd ℝ G univ) (hG : Work G V)
    (hg₀ : G 0 = 0) (ho : ∀ x, F (-x) = -F x)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, SamePositionsOrder m (posMap r.complete |t|) (posMap hg |t|))
    (hd : ∀ i, ContDiff ℝ 1 (Function.uncurry (D i)))
    (he : ∀ s x, F (s • x) - G (s • x) = s • D 0 s x)
    (hs : ∀ i s x, D i s x = D i 0 x + s^2 • D (i+1) s x) :
    ∀ i : ℕ, 2*i ≤ m+2 → ∀ s x,
      F (s • x) - G (s • x) - s^(2*i+1) • D i s x ∈ quiet A T L := by
  intro i
  induction i with
  | zero =>
    intro _ s x
    rw [he, Nat.mul_zero, Nat.zero_add, pow_one, sub_self]
    exact (quiet A T L).zero_mem
  | succ i ih =>
    intro hi s x
    have hm : 2*i ≤ m := by omega
    have prev := ih (by omega)
    have term := c.coefficient_of_strips r af hg ag hG hg₀ ho hl hn
      (fun t ht => ((hj t ht).mono hm).2) (hd i) prev x
    have eq := prev s x
    rw [hs i s x, smul_add, smul_smul, ← pow_add,
      show 2*i+1+2 = 2*(i+1)+1 by omega, add_comm (_ • D i 0 x), ← sub_sub] at eq
    exact ((quiet A T L).sub_mem_iff_left ((quiet A T L).smul_mem _ term)).mp eq

/-- All odd coefficients through total jet order minus two are invisible. -/
theorem Cubic.order_terms (c : Cubic F P A T N)
    (r : Split F U A T) (af : AnalyticOnNhd ℝ F univ)
    (hg : Complete G) (ag : AnalyticOnNhd ℝ G univ) (hG : Work G V)
    (hg₀ : G 0 = 0) (ho : ∀ x, F (-x) = -F x)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, SamePositionsOrder m (posMap r.complete |t|) (posMap hg |t|))
    (hd : ∀ i, ContDiff ℝ 1 (Function.uncurry (D i)))
    (he : ∀ s x, F (s • x) - G (s • x) = s • D 0 s x)
    (hs : ∀ i s x, D i s x = D i 0 x + s^2 • D (i+1) s x) :
    ∀ i : ℕ, 2*i ≤ m → ∀ x, D i 0 x ∈ quiet A T L := by
  intro i hi
  exact c.coefficient_of_strips r af hg ag hG hg₀ ho hl hn
    (fun t ht => ((hj t ht).mono hi).2) (hd i)
    (c.order_remainder r af hg ag hG hg₀ ho hl hn hj hd he hs i (by omega))

assert_kernel_only SamePositionsOrder
assert_kernel_only SamePositionsOrder.mono
assert_kernel_only SamePositionsOrder.seven
assert_kernel_only MatchAt.positions_order
assert_kernel_only Refocus.Split.resonance_of_order
assert_kernel_only Cubic.order_remainder
assert_kernel_only Cubic.order_terms

end TetraStereo.Engine.RingSaddle.Passage
end
