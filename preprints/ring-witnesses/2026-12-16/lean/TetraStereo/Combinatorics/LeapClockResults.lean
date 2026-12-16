import TetraStereo.Combinatorics.LeapClockFormula
import TetraStereo.Combinatorics.LeapClockExtrema

/-!
# Ring witness costs and prime-clock displacement

The deleted primes are enumerated from index zero. The minimum-cost identity
is needed only eventually, leaving the one-shift convention immaterial.
PrimorialLaw concerns the unrestricted cost alone. Law and Balance are the
analytic expansion and endpoint conventions of the erasure model.
-/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

section Abstract
variable {S : Set ℕ} {q C D : ℕ → ℕ} {G : ℝ → ℝ → ℝ} {A R : ℝ → ℝ}
  (inc : StrictMono q) (range : Set.range q = {p : ℕ | p.Prime ∧ p ∈ S})
  (cost : ∀ᶠ m in atTop, D m = ∏ i ∈ Finset.range m, q i) (pnt : PrimorialLaw C)
  (base : Law G A)
  (bal : ∀ᶠ L in atTop, Balance (fun r => G L r - (primes S).loss L r) (R L))

include inc range cost pnt base bal

/-- A cost limit always predicts the clipped threshold. -/
theorem witness_clipped {d : ℝ} (lim : Tendsto (WitnessScale C D) atTop (𝓝 d)) :
    Tendsto (fun L => R L - clip (A L + d)) atTop (𝓝 0) :=
  (primes S).plain_clipped base bal ((plain_cost_limit inc range cost pnt d).mpr lim)

/-- Equivalence for every candidate shift whose translated profile stays
uniformly interior. No density hypothesis or positivity of d is needed. -/
theorem witness_limit {d δ : ℝ} (hd : 0 < δ)
    (sep : ∀ᶠ L in atTop, A L + d ∈ Icc δ (1-δ)) :
    Tendsto (fun L => R L - A L) atTop (𝓝 d) ↔ Tendsto (WitnessScale C D) atTop (𝓝 d) :=
  ((primes S).contrast_limit base bal hd sep).trans (plain_cost_limit inc range cost pnt d)

/-- Equality of the two lower and upper asymptotic bound sets also
covers oscillations, assuming only a lower bound for the reference
and eventual interiority of the observed threshold. -/
theorem witness_bounds {a : ℝ} (floor : ∀ᶠ L in atTop, a ≤ A L)
    (inside : ∀ᶠ L in atTop, R L ∈ Ioo (0:ℝ) 1) :
    SameBounds (fun L => R L - A L) (WitnessScale C D) :=
  ((primes S).contrast_bounds base bal floor inside).trans (plain_cost_bounds inc range cost pnt)

theorem witness_extrema {a : ℝ} (floor : ∀ᶠ L in atTop, a ≤ A L)
    (inside : ∀ᶠ L in atTop, R L ∈ Ioo (0:ℝ) 1) :
    liminf (fun L => R L - A L) atTop = liminf (WitnessScale C D) atTop ∧
    limsup (fun L => R L - A L) atTop = limsup (WitnessScale C D) atTop := by
  apply (witness_bounds inc range cost pnt base bal floor inside).extrema
    (b := 1-a) (Eventually.of_forall fun _ => by unfold WitnessScale; positivity)
  filter_upwards [floor,inside] with L l u
  exact sub_le_sub u.2.le l

omit base bal in
theorem witness_density (d : ℝ) :
    Tendsto (primes S).density atTop (𝓝 (4*d)) ↔ Tendsto (WitnessScale C D) atTop (𝓝 d) :=
  Iff.trans ⟨(primes S).plain_of_density,(primes S).density_of_plain⟩
    (plain_cost_limit inc range cost pnt d)

end Abstract

/-! The following results use the finite deterministic signal with a
common reference. Only the complete score expansion is an analytic input.
Both the primorial asymptotic and threshold balance follow in Lean. -/

variable {S : Set ℕ} {p q C D : ℕ → ℕ} {M A : ℝ → ℝ}
  (incP : StrictMono p) (rangeP : Set.range p = {i : ℕ | i.Prime})
  (costP : ∀ᶠ m in atTop, C m = ∏ i ∈ Finset.range m, p i)
  (incQ : StrictMono q) (rangeQ : Set.range q = {i : ℕ | i.Prime ∧ i ∈ S})
  (costQ : ∀ᶠ m in atTop, D m = ∏ i ∈ Finset.range m, q i)
  (base : Law (completeScore M) A)

include incP rangeP costP incQ rangeQ costQ base

theorem prime_witness_limit {d δ : ℝ} (hd : 0 < δ)
    (sep : ∀ᶠ L in atTop, A L + d ∈ Icc δ (1-δ)) :
    Tendsto (fun L => threshold S M L - A L) atTop (𝓝 d) ↔
      Tendsto (WitnessScale C D) atTop (𝓝 d) :=
  witness_limit incQ rangeQ costQ (primorial_of_score incP rangeP costP base (complete_contrast M))
    base (threshold_balance S M) hd sep

theorem prime_witness_clipped {d : ℝ} (h : Tendsto (WitnessScale C D) atTop (𝓝 d)) :
    Tendsto (fun L => threshold S M L - clip (A L + d)) atTop (𝓝 0) :=
  witness_clipped incQ rangeQ costQ (primorial_of_score incP rangeP costP base (complete_contrast M))
    base (threshold_balance S M) h

theorem prime_witness_extrema {a : ℝ} (floor : ∀ᶠ L in atTop, a ≤ A L)
    (inside : ∀ᶠ L in atTop, threshold S M L ∈ Ioo (0:ℝ) 1) :
    liminf (fun L => threshold S M L - A L) atTop = liminf (WitnessScale C D) atTop ∧
    limsup (fun L => threshold S M L - A L) atTop = limsup (WitnessScale C D) atTop :=
  witness_extrema incQ rangeQ costQ (primorial_of_score incP rangeP costP base (complete_contrast M))
    base (threshold_balance S M) floor inside

/-- Direct comparison of two observed thresholds with the literal cost ratio. -/
theorem observed_witness_limit {d δ : ℝ} (hd : 0 < δ)
    (sep : ∀ᶠ L in atTop, A L + d ∈ Icc δ (1-δ))
    (ref : ∀ᶠ L in atTop, A L ∈ Icc (0:ℝ) 1) :
    Tendsto (fun L => threshold S M L - threshold ∅ M L) atTop (𝓝 d) ↔
    Tendsto (fun m : ℕ => (1/2:ℝ) * ((C m : ℝ) / √(D m : ℝ)) ^ (1 / (m:ℝ))) atTop (𝓝 d) := by
  have hp (i) : (p i).Prime := (show p i ∈ {q : ℕ | q.Prime} from
    rangeP ▸ Set.mem_range_self i)
  have hq (i) : (q i).Prime := (show (q i).Prime ∧ q i ∈ S from
    (show q i ∈ {q : ℕ | q.Prime ∧ q ∈ S} from rangeQ ▸ Set.mem_range_self i)).1
  rw [observed_iff base ref,prime_witness_limit incP rangeP costP incQ rangeQ costQ base hd sep]
  have e : WitnessScale C D =ᶠ[atTop]
      (fun m : ℕ => (1/2:ℝ) * ((C m : ℝ) / √(D m : ℝ)) ^ (1 / (m:ℝ))) := by
    filter_upwards [cost_positive hp costP,cost_positive hq costQ] with m a b
    exact WitnessScale.eq a b
  exact tendsto_congr' e

end
assert_kernel_only witness_clipped
assert_kernel_only witness_limit
assert_kernel_only witness_bounds
assert_kernel_only witness_extrema
assert_kernel_only witness_density
assert_kernel_only prime_witness_limit
assert_kernel_only prime_witness_clipped
assert_kernel_only prime_witness_extrema
assert_kernel_only observed_witness_limit
end TetraStereo.Combinatorics.Universal.Erasure
