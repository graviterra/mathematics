import TetraStereo.Gaussian.ProbabilityWeightsProbes
import TetraStereo.Gaussian.ProbabilityMaskSimilarity

/-!
# Graviterra — support from vector equations alone

For an arbitrary weighted operator, nonzero fixed vectors, nonzero
doubling vectors and failure of a quadratic identity detect the three
components. The intertwiner in the converse need not preserve ranks
or even the old predicates.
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
open Gaussian.Cycle (test test_map)

variable [Module ℚ (Gaussian.V I u hu)] (s : Gaussian.Selection D)
  (x : Weighted D a b X) (y : Weighted D c d Y)
include s
include x

theorem Weighted.witnesses :
    (a = 0 ↔ ¬ ∃ v, test (some false) X v) ∧
    (b = 0 ↔ ¬ ∃ v, test (some true) X v) ∧
    (1-a-b = 0 ↔ ¬ ∃ v, test none X v) := by
  obtain ⟨p,q⟩ := x.parts s
  obtain ⟨r,t⟩ := x.eigenranks s
  have h := eigen_zero p
  have k := eigen_zero q
  have l := third_zero p q
  rw [r] at h
  rw [t] at k
  rw [r,t] at l
  exact ⟨h,k,l⟩

include y

theorem Weighted.support (g : W ≃ₗ[ℚ] W) (e : ∀ v, g (X v) = Y (g v)) :
    SameSupport a b c d := by
  have back (v) : g.symm (Y v) = X (g.symm v) :=
    g.injective (by rw [g.apply_symm_apply,e,g.apply_symm_apply])
  have w (i : Option Bool) : (∃ v, test i X v) ↔ ∃ v, test i Y v :=
    ⟨fun ⟨v,hv⟩ => ⟨_,test_map g e hv⟩,fun ⟨v,hv⟩ => ⟨_,test_map g.symm back hv⟩⟩
  obtain ⟨p,q,r⟩ := x.witnesses s
  obtain ⟨m,n,t⟩ := y.witnesses s
  exact ⟨p.trans ((w _).not.trans m.symm), q.trans ((w _).not.trans n.symm),
    r.trans ((w _).not.trans t.symm)⟩

#print axioms Weighted.witnesses
#print axioms Weighted.support

end Graviterra.ProbabilityMask
