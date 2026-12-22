import TetraStereo.Gaussian.ProbabilityWeightsOrbit
import TetraStereo.Gaussian.ProbabilityWeightsMetric

/-!
# Graviterra — what the score metric, degree law and vector orbit retain

The score metric remembers the ordered weights. The real degree law
remembers the unordered pair. Vector conjugacy remembers exactly which
of the three components occur. All of these conclusions use just the
weighted score identities on a selected Gaussian diagram.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear ScalarTable ScalarTerms
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} {a b c d : ℝ}
  {D : Old (Space (gaussian I u hu))} {X Y : AddMonoid.End (Space (gaussian I u hu))}

local notation "S" => gaussian I u hu
local notation "W" => Space S
local notation "𝟙" => AddMonoidHom.id W
local notation "𝟚" => Gaussian.Cycle.twice W
local notation "U₀" => shear I u hu
open ScalarIteration

variable [Module ℚ (Gaussian.V I u hu)] (s : Gaussian.Selection D)
  (x : Weighted D a b X) (y : Weighted D c d Y)
include s
include x

theorem Weighted.mixture : Mixture D 𝟙 𝟚 U₀ X a b := by
  obtain ⟨p,q,r⟩ := x.triangle s
  refine ⟨D.diag,Gaussian.Cycle.twice_old s.linear,separated,fun _ _ h => h,
    double_stable s.ctx.inside,s.admissible_shear,x.graph,p,q,r,?_⟩
  intro n P hp
  exact x.kernels hp prev next

theorem Weighted.curve :
    History.curve D X = fun t => max (t*a-1) 0 + max (t*b-1) 0 :=
  (x.mixture s).real_curve s.ctx.inside s.closed s.linear (x.keep s)

theorem Weighted.law :
    History.law D X s.ctx.inside s.closed (x.keep s) =
      RealDegree.componentLaw a + RealDegree.componentLaw b :=
  (x.mixture s).real_law s.ctx.inside s.closed s.linear (x.keep s)

theorem Weighted.missing :
    (distribution s.ctx.inside s.closed s.linear x.graph (x.keep s)).infinity = 1-a-b :=
  (x.mixture s).infinite s.ctx.inside s.closed s.linear (x.keep s)

theorem Weighted.rate_eq : rate D X = max a b :=
  (x.mixture s).real_rate s.ctx.inside s.closed s.linear (x.keep s)

include y

theorem Weighted.law_iff :
    History.law D X s.ctx.inside s.closed (x.keep s) =
      History.law D Y s.ctx.inside s.closed (y.keep s) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  (x.mixture s).law_iff s.ctx.inside s.closed s.linear (x.keep s) (y.mixture s) (y.keep s)

theorem Weighted.classification :
    (∀ ε, Accuracy D X Y ε ↔ max |a-c| |b-d| ≤ ε) ∧
    (Agrees (ranked S) D X Y ↔ a = c ∧ b = d) ∧
    ((∃ g, ScalarSingle.Motion D X Y g) ↔ a = c ∧ b = d) ∧
    (History.law D X s.ctx.inside s.closed (x.keep s) =
      History.law D Y s.ctx.inside s.closed (y.keep s) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    (Gaussian.SameOldOrbit D X Y ↔ SameSupport a b c d) ∧
    ((∃ g : W ≃ₗ[ℚ] W, ∀ v, g (X v) = Y (g v)) ↔ SameSupport a b c d) :=
  ⟨fun _ => x.accuracy_iff s y,x.score_iff s y,x.motion_iff s y,x.law_iff s y,
    x.iff_orbit s y,x.iff_linear s y⟩

#print axioms Weighted.mixture
#print axioms Weighted.curve
#print axioms Weighted.law
#print axioms Weighted.missing
#print axioms Weighted.rate_eq
#print axioms Weighted.law_iff
#print axioms Weighted.classification

end Graviterra.ProbabilityMask
