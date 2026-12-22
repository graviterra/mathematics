import TetraStereo.Gaussian.ProbabilityMaskGaussian
import TetraStereo.Gaussian.ProbabilityMaskSimilarity

/-!
# Graviterra — changing the proportions inside a single vector orbit

The same conjugator preserves every old predicate. The profile and
optimal rate are computed in the fixed original ranked geometry.
-/

noncomputable section
namespace Graviterra.Gaussian
open Set Function Hat Shear ScalarTerms ScalarTable ProbabilityMask ScalarIteration
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)] {D : Old (V I u hu)}
  {A B C F : Region} {a b c d : ℝ}

private theorem uniform_identity (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ Filter.atTop) : common (AddMonoidHom.id (V I u hu)) :=
  ⟨(ambient (model I u hu)).alg.diag,fun _ => rfl⟩

theorem Selection.rearrange (s : Selection D) (p : Partition A B a b) (q : Partition C F c d)
    (e : SameSupport a b c d) :
    SameOldOrbit D (ProbabilityMask.action A B (shear I u hu))
      (ProbabilityMask.action C F (shear I u hu)) := by
  obtain ⟨j,k,h⟩ := similarity I u hu p q e
  have first := uniform_identity I u hu
  have second : common (Cycle.twice (V I u hu)) :=
    ⟨s.ctx.inside (Cycle.twice_old s.linear),
      ProbabilityMask.visible s.keep_prefix (Cycle.twice_old s.linear)⟩
  have third : common (shear I u hu) := ⟨s.admissible_shear.graph,uniform_shear I u hu⟩
  exact ⟨j,h _ _ _ first second third,
    fun {_} [_] {_} hp => k (s.ctx.inside hp) (fun f => s.keep_prefix f hp)⟩

namespace ContinuousFamily

abbrev Parameter := RealDegree.Bracket.rangeA

theorem parts (a : Parameter) : ∃ A B, Partition A B a.val (5/6-a.val) :=
  ProbabilityMask.realize (by linarith only [a.property.1]) (by linarith only [a.property.2])
    (by linarith only)

def first (a : Parameter) := (parts a).choose
def second (a : Parameter) := (parts a).choose_spec.choose

theorem partition (a : Parameter) : Partition (first a) (second a) a.val (5/6-a.val) :=
  (parts a).choose_spec.choose_spec

theorem shared_support (a b : Parameter) :
    SameSupport a.val (5/6-a.val) b.val (5/6-b.val) := by
  have x : 0 < a.val := by linarith only [a.property.1]
  have y : 0 < b.val := by linarith only [b.property.1]
  have z : 0 < 5/6-a.val := by linarith only [a.property.2]
  have t : 0 < 5/6-b.val := by linarith only [b.property.2]
  exact ⟨iff_of_false x.ne' y.ne',iff_of_false z.ne' t.ne',
    iff_of_false (by linarith only) (by linarith only)⟩

def member (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ Filter.atTop) (a : Parameter) :=
  ProbabilityMask.action (first a) (second a) (shear I u hu)

variable (s : Selection D)
include s

theorem fits (a : Parameter) : ProbabilityMask.Fits D a.val (member I u hu a) :=
  s.family a.property (partition a)

theorem orbit (a b : Parameter) : SameOldOrbit D (member I u hu a) (member I u hu b) :=
  s.rearrange (partition a) (partition b) (shared_support a b)

theorem distinct_rates (a b : Parameter) :
    rate D (member I u hu a) = rate D (member I u hu b) ↔ a = b := by
  rw [(fits s a).exact_rate,(fits s b).exact_rate]
  exact Subtype.val_inj

#print axioms Selection.rearrange
#print axioms parts
#print axioms partition
#print axioms shared_support
#print axioms fits
#print axioms orbit
#print axioms distinct_rates

end ContinuousFamily
end Graviterra.Gaussian
end
