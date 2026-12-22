import TetraStereo.Gaussian.ProbabilityWeightsSupport
import TetraStereo.Gaussian.ProbabilityMaskOrbit
import TetraStereo.Gaussian.ScalarSingleOrbit

/-!
# Graviterra — vector orbits of every weighted operator

Instantiate the two proportions by canonical prefix masks. Classification
of arithmetic score profiles transports an arbitrary weighted operator
to this model. Changing the positive proportions then needs just the
mask rearrangement. Thus support suffices even without specifying an
initial matrix, partition, arithmetic graph or preserving map.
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
open Gaussian (SameOldOrbit)

variable [Module ℚ (Gaussian.V I u hu)] (s : Gaussian.Selection D)
  (x : Weighted D a b X) (y : Weighted D c d Y)
include s

theorem partition_weighted {A B : Region} (p : Partition A B a b) :
    Weighted D a b (action A B U₀) := by
  have q := experiment s.ctx.inside s.linear s.keep_prefix s.admissible_shear
    (Gaussian.uniform_shear I u hu) p
  intro J K L _ _ _ P hp i o k
  exact observations s.ctx.inside s.keep_prefix q (Gaussian.uniform_shear I u hu) p hp i o k

theorem weighted_iff : (∃ T, Weighted D a b T) ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ 1-a-b := by
  constructor
  · rintro ⟨T,h⟩
    exact h.triangle s
  rintro ⟨p,q,r⟩
  obtain ⟨A,B,t⟩ := realize p q (by linarith only [r])
  exact ⟨_,partition_weighted s t⟩

include x

theorem Weighted.canonical {A B : Region} (p : Partition A B a b) :
    SameOldOrbit D X (action A B U₀) :=
  ScalarSingle.same_old_orbit s.ctx.inside s.linear x.graph (partition_weighted s p).graph
    (x.agrees (partition_weighted s p))

theorem Weighted.representation :
    ∃ A B, Partition A B a b ∧ SameOldOrbit D X (action A B U₀) := by
  obtain ⟨p,q,r⟩ := x.triangle s
  obtain ⟨A,B,t⟩ := realize p q (by linarith only [r])
  exact ⟨A,B,t,x.canonical s t⟩

theorem Weighted.keep : Preserves D X := by
  obtain ⟨A,B,_,j,e,fixed⟩ := x.representation s
  intro J _ P hp v hv
  apply (fixed hp (X ∘ v)).mpr
  have eq : j ∘ X ∘ v = action A B U₀ ∘ (j ∘ v) := funext fun t => e (v t)
  rw [eq]
  exact preserving s.ctx.inside s.keep_prefix s.admissible_shear A B hp _
    ((fixed hp v).mp hv)

theorem Weighted.bijective : Bijective X := by
  obtain ⟨A,B,p,j,e,_⟩ := x.representation s
  have h : Bijective (action A B U₀) := invertible s.linear s.keep_prefix
    (Gaussian.uniform_shear I u hu) p (shear_bijective I u hu)
  constructor
  · intro v w eq
    exact j.injective (h.1 ((e v).symm.trans ((congrArg j eq).trans (e w))))
  intro v
  obtain ⟨w,hw⟩ := h.2 (j v)
  obtain ⟨z,rfl⟩ := j.surjective w
  exact ⟨z,j.injective ((e z).trans hw)⟩

include y

theorem Weighted.iff_orbit : SameOldOrbit D X Y ↔ SameSupport a b c d := by
  constructor
  · rintro ⟨j,e,_⟩
    exact x.support s y j e
  intro h
  obtain ⟨A,B,p,r⟩ := x.representation s
  obtain ⟨C,F,q,t⟩ := y.representation s
  exact r.trans ((s.rearrange p q h).trans t.symm)

theorem Weighted.iff_linear :
    (∃ g : W ≃ₗ[ℚ] W, ∀ v, g (X v) = Y (g v)) ↔ SameSupport a b c d := by
  constructor
  · rintro ⟨g,e⟩
    exact x.support s y g e
  intro h
  obtain ⟨g,e,_⟩ := (x.iff_orbit s y).mpr h
  exact ⟨g,e⟩

theorem Weighted.motion_iff : (∃ g, ScalarSingle.Motion D X Y g) ↔ a = c ∧ b = d :=
  (ScalarSingle.agrees_iff_motion s.ctx.inside s.linear x.graph y.graph).symm.trans
    (x.score_iff s y)

#print axioms partition_weighted
#print axioms weighted_iff
#print axioms Weighted.canonical
#print axioms Weighted.representation
#print axioms Weighted.keep
#print axioms Weighted.bijective
#print axioms Weighted.iff_orbit
#print axioms Weighted.iff_linear
#print axioms Weighted.motion_iff

end Graviterra.ProbabilityMask
