import Mathlib.MeasureTheory.Measure.Prokhorov

/-! All lower subsets of the rationals, including open and closed endpoints
and the two improper cuts. Reading each bit is a clopen test. -/
namespace Graviterra.CutLaw
open MeasureTheory Set

abbrev Cuts := {x : ℚ → Bool // Antitone x}
def hit (p : ℚ) : Set Cuts := {x | x.val p = true}

lemma hit_clopen (p : ℚ) : IsClopen (hit p) := by
  have h : IsClopen ({true} : Set Bool) := ⟨isClosed_discrete _,isOpen_discrete _⟩
  exact h.preimage ((continuous_apply p).comp continuous_subtype_val)

lemma measurable_hit (p : ℚ) : MeasurableSet (hit p) :=
  (hit_clopen p).isOpen.measurableSet

instance cutsCompact : CompactSpace Cuts :=
  by
    letI : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
    exact isCompact_iff_compactSpace.mp (isClosed_antitone.isCompact)

#print axioms measurable_hit
#print axioms cutsCompact
end Graviterra.CutLaw
