import TetraStereo.Combinatorics.AlphabetPlacementSchedule

/-!
# From common-chain readings to the nonnested code estimate

The input is a family of readings on individual chains. The only
identifications are the signed constant and the positive elementary
partition flags. A three-loss path derives every positive incidence.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet GridMetric Replication Real SignedSelection SignedOrbit Expression
open ProbabilityTheory MeasureTheory Set
open scoped NNReal
noncomputable section
variable {A X Y L : Type} [Fintype A] [CompleteLattice L] {R : Rank L}
  (G : Geometry R)

/-- Intersection length of two entropy intervals in bits. The constant
layer covers every interval. -/
def overlap (v : ℝ → A → X) (first : ℝ) (i j : Option ℝ) :=
  entropy (v (max (i.getD first) (j.getD first))) / Real.log 2

/-- Only pairings along a single chain and single-flag marginals are
specified. Neither mixed-chain pairings nor flag formulas are inputs. -/
structure Readings (A : Type) [Fintype A] where
  p : Setoid A → GridMetric.Flag R
  signed : ℝ → GridMetric.Flag R
  chart : ∀ {X : Type} {v : ℝ → A → X} {first : ℝ}, LossPath v first →
    ChainReading G (overlap v first)
  full : ∀ {X : Type} {v : ℝ → A → X} {first : ℝ} (h : LossPath v first) a,
    (chart h).read (.initial a) = signed a
  layer : ∀ {X : Type} {v : ℝ → A → X} {first : ℝ} (h : LossPath v first) t,
    (chart h).read (.unit t) = positive p (v t)
  normal : ∀ {X : Type} {v : ℝ → A → X} {first : ℝ} (h : LossPath v first) x,
    ∃ s : ℝ≥0, ∀ t, R.r (((chart h).read x).cut t) = (gaussianReal 0 s).real (Ici t)

private def trial (f : A → X) (g : A → Y) (t : ℝ) (a : A) :=
  (if t ≤ 0 then some a else none, if t ≤ 1 then some (f a) else none,
   if t ≤ 2 then some (g a) else none)

omit [Fintype A] in
private theorem equalTrial (f : A → X) (g : A → Y) (t : ℝ) (a b : A) :
    trial f g t a = trial f g t b ↔
    (t ≤ 0 → a = b) ∧ (t ≤ 1 → f a = f b) ∧ (t ≤ 2 → g a = g b) := by
  unfold trial
  split_ifs <;> simp_all

omit [Fintype A] in
private theorem trialPath (f : A → X) (g : A → Y) : LossPath (trial f g) 0 := by
  refine ⟨?_,?_,⟨3,?_⟩,?_⟩
  · intro t u le a b e
    rw [equalTrial] at e ⊢
    exact ⟨fun h => e.1 (le.trans h), fun h => e.2.1 (le.trans h), fun h => e.2.2 (le.trans h)⟩
  · exact fun a b e => ((equalTrial _ _ _ _ _).mp e).1 le_rfl
  · intro a b
    norm_num [equalTrial]
  · intro t a b e
    rw [equalTrial] at e
    by_cases h : t ≤ 0
    · exact ⟨t-1,by linarith,congrArg _ (e.1 h)⟩
    by_cases i : t ≤ 1
    · refine ⟨t/2,by linarith,?_⟩
      rw [equalTrial]
      exact ⟨fun _ => by linarith,fun _ => e.2.1 i,fun _ => e.2.2 (by linarith)⟩
    by_cases j : t ≤ 2
    · refine ⟨(t+1)/2,by linarith,?_⟩
      rw [equalTrial]
      exact ⟨fun _ => by linarith,fun _ => by linarith,fun _ => e.2.2 j⟩
    refine ⟨(t+2)/2,by linarith,?_⟩
    rw [equalTrial]
    exact ⟨fun _ => by linarith,fun _ => by linarith,fun _ => by linarith⟩

namespace Readings
variable {G} (M : Readings G A)

theorem incidence : Incidence G M.p := by
  intro X Y f g r
  let h := trialPath f g
  have one : positive M.p (trial f g 1) = positive M.p f := by
    apply congrArg M.p
    ext a b
    change trial f g 1 a = trial f g 1 b ↔ f a = f b
    rw [equalTrial]
    norm_num
    exact r a b
  have two (a b : A) : trial f g 2 a = trial f g 2 b ↔ g a = g b := by
    norm_num [equalTrial]
  have pos : positive M.p (trial f g 2) = positive M.p g := by
    apply congrArg M.p
    ext a b
    exact two a b
  have eq (a : A) : mass (trial f g 2) a = mass g a := by
    apply le_antisymm
    · exact mass_le_of_refines _ _ (fun a b => (two a b).mp) _
    · exact mass_le_of_refines _ _ (fun a b => (two a b).mpr) _
  rw [← one,← pos,← M.layer h,← M.layer h,(M.chart h).pairing]
  change entropy (trial f g (max 1 2)) / log 2 = entropy g / log 2
  rw [max_eq_right (by norm_num : (1:ℝ) ≤ 2)]
  simp only [entropy,eq]

variable {v : ℝ → A → X} {first : ℝ} {S : Finset ℝ}
theorem assembled (h : LossPath v first) (s : Schedule S) (n : ℕ) :
    (M.chart h).read (s.form.normed n) =
    assemble (plus G) (scale G (1 / √(n:ℝ)) (M.signed s.start))
      (scaled (scale G) s.weight n (fun t => positive M.p (v t))) s.times := by
  rw [Schedule.form,ChainReading.assembledRead,M.full]
  simp only [M.layer]

theorem variance (h : LossPath v first) (x : Expression) :
    ∃ z : ℝ≥0, (z:ℝ) = gram (overlap v first) x x ∧
      ∀ t, R.r (((M.chart h).read x).cut t) = (gaussianReal 0 z).real (Ici t) := by
  obtain ⟨z,m⟩ := M.normal h x
  exact ⟨z,(gaussianEnergy G _ m).symm.trans ((M.chart h).energy x),m⟩

end Readings
#print axioms Readings.incidence
#print axioms Readings.assembled
#print axioms Readings.variance
end
end Graviterra.AlphabetPlacement
