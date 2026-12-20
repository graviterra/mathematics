import TetraStereo.Combinatorics.AlphabetPlacementCuts

/-!
# The incidence test for positive partition readings

Only the comparable-pair scores are prescribed. For arbitrary unequal
cells, the common refinement is the kernel of the pair observation.
No law of its joint reading with the two endpoints is needed.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet GridMetric Replication Real SignedOrbit SignedSelection
noncomputable section

variable {A X Y L : Type} [Fintype A] [CompleteLattice L] {R : Rank L} (G : Geometry R)

/-- An observation is represented by its actual equivalence relation on A. -/
def positive (p : Setoid A → Flag R) (f : A → X) := p (Setoid.ker f)

/-- Exactly the common-chain pairing on positive unit intervals, in bits. -/
def Incidence (p : Setoid A → Flag R) : Prop :=
  ∀ {X Y : Type} (f : A → X) (g : A → Y), (∀ a b, f a = f b → g a = g b) →
    cross G (positive p f) (positive p g) = entropy g / log 2

namespace Incidence
variable {G} {p : Setoid A → Flag R} (h : Incidence G p)
include h

theorem energy (f : A → X) :
    sq G (positive p f) (origin G) = entropy f / log 2 := by
  have t := sq_expansion G (positive p f) (positive p f)
  rw [sq_same, h f f (fun _ _ e => e)] at t
  linarith

theorem nested (f : A → X) (g : A → Y) (r : ∀ a b, f a = f b → g a = g b) :
    sq G (positive p f) (positive p g) = (entropy f - entropy g) / log 2 := by
  rw [sq_expansion,h.energy,h.energy,h f g r]
  ring

theorem refinement (f : A → X) (g : A → Y) :
    sq G (positive p (pair f g)) (positive p g) = conditional f g / log 2 := by
  rw [h.nested (pair f g) g (fun _ _ e => congrArg Prod.snd e),chain]

/-- The sharper bound before replacing the two conditional entropies
by twice their sum. It is exact on nested pairs. -/
theorem rootBound (f : A → X) (g : A → Y) :
    √(sq G (positive p f) (positive p g)) ≤
      √(conditional g f / log 2) + √(conditional f g / log 2) := by
  have comm : positive p (pair f g) = positive p (pair g f) := by
    apply congrArg p
    ext a b
    change (f a,g a) = (f b,g b) ↔ (g a,f a) = (g b,f b)
    simp [and_comm]
  have e := AlphabetPlacement.triangle G (positive p f) (positive p (pair f g)) (positive p g)
  rw [sq_symm G (positive p f) (positive p (pair f g)),h.refinement f g,comm,h.refinement g f] at e
  exact e

theorem edge (f : A → X) (g : A → Y) :
    sq G (positive p f) (positive p g) ≤ 2 * variation f g := by
  have b := (Real.sqrt_le_iff.mp (h.rootBound f g)).2
  have nn : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have u := Real.sq_sqrt (div_nonneg (conditional_nonneg g f) nn)
  have v := Real.sq_sqrt (div_nonneg (conditional_nonneg f g) nn)
  rw [variation,add_div]
  linarith only [b,u,v,sq_nonneg (√(conditional g f / log 2) - √(conditional f g / log 2))]

end Incidence

namespace Diagram
variable {d : ℕ} {q : Fin d → ℕ} (D : Diagram q) {n : ℕ}
  {f : ∀ j : Index q, D.source n j.1 ≃ D.target n j}
  (P : Layout q (D.source n) (D.target n) f)

/-- One endpoint marginal and the common-chain pairing suffice.
The second endpoint may be singular. -/
theorem cutError {k : ℕ} (hn : n = 2^k) (u : D.uniformError P)
    (j : Index q) {v : ℝ → (D.toFormat j).space → X} {first : ℝ} (h : LossPath v first)
    {p : Setoid (Cube (P.src j.1)) → GridMetric.Flag R} (ip : Incidence G p)
    (base : GridMetric.Flag R) (w : ℝ → ℝ) (hw : ∀ i, 0 ≤ w i) (times : List ℝ)
    (x y : GridMetric.Flag R)
    (hx : x = assemble (plus G) base
      (scaled (scale G) w n (fun t => positive p (D.original P j v first t))) times)
    (hy : y = assemble (plus G) base
      (scaled (scale G) w n (fun t => positive p (D.moved P j v first t))) times)
    {s : NNReal} {b : ℝ} (hb : 0 < b) (hs : b ≤ (s:ℝ))
    (m : ∀ t, R.r (x.cut t) = MeasureTheory.Measure.real (ProbabilityTheory.gaussianReal 0 s)
      (Set.Ici t)) (a : ℝ) :
    cutGap x y a ≤ (2 * (√(2 * π * b))⁻¹ + 2 * D.cost j * (times.map w).sum^2) * rate^k := by
  apply gaussianGap G x y hb hs m _ a
  subst n
  rw [hx,hy]
  exact D.flagError P G (by positivity) u j h base _ _ w hw times (fun t => ip.edge _ _)
end Diagram

#print axioms Incidence.nested
#print axioms Incidence.refinement
#print axioms Incidence.rootBound
#print axioms Incidence.edge
#print axioms Diagram.cutError
end
end Graviterra.AlphabetPlacement
