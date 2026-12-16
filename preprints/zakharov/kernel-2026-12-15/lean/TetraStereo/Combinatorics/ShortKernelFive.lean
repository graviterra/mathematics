import TetraStereo.Combinatorics.ShortKernelRead
import TetraStereo.Combinatorics.ShortKernelPatch
import TetraStereo.Combinatorics.ShortKernelPropagate
import TetraStereo.Combinatorics.ShortKernelTransfer

/-!
# No six-point discrepancy in dimension five

In the only exceptional chart, the overlapping nine-label lines carry
enough small integer equations to transfer the whole witness. Either
direction of a discrepancy would give a size at least 48 on both sides.
-/
namespace Zakharov.Last
open Family EmptySimplexPacking
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private abbrev Lines :=
  {q : Face.I × Face.I × Face.I × Face.I // Face.Distinct q.1 q.2.1 q.2.2.1 q.2.2.2}

theorem chart_transfer (hp : 2^1048576 < p) (h4 : L 4 = 21) (C : ChartLift p 48) :
    48 ≤ L 5 ∧ ∀ q : ℕ, q.Prime → 2^1048576 < q → 48 ≤ weak q 5 := by
  have mass := @triangle_model 48 C.Y C.b C.flats C.pull C.mem rfl h4.le (C.line hp)
  have data (i j k l : Face.I) (h : Face.Distinct i j k l) :=
    Tetra.line_sites i j k l h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  have patches (i j k l : Face.I) (h : Face.Distinct i j k l) :=
    patch hp C (Tetra.tail (along i j)) (Tetra.tail (center l)) (Tetra.tail (along k j))
      (data i j k l h).2.2.2.1 (data i j k l h).2.2.2.2 (mass h).2.1
      (mass (show Face.Distinct l i j k by unfold Face.Distinct at *; grind)).2.2
      (mass (show Face.Distinct k j i l by unfold Face.Distinct at *; grind)).2.1
  choose f W localData using fun q : Lines =>
    patches q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2 q.property
  have hx (j) : Local f W (fun i => chartX C i j) := by
    intro q
    exact coordinates C _ _ _ (f q) (W q) (localData q).2.1 (localData q).2.2.1 j
  have hg (v) (hv : Local f W v) : v ∈ LinearMap.range (ShortDimension.ev (chartX C)) := by
    apply propagate hp h4 C v
    intro i j k l h
    let q : Lines := ⟨(i,j,k,l),h⟩
    exact intercepts C _ _ _ (f q) (W q) (data i j k l h).2.2.2.1
      (localData q).1 (localData q).2.2.1 v (hv q)
  obtain ⟨A,ha⟩ := glue_local hp f W (chartX C) hx hg (fun q => (localData q).2.2.2)
  exact ha.from_prime hp C.hollow

/-- The exceptional cases of the six-point bound cannot occur. -/
theorem distance_five (hp : 2^1048576 < p) :
    weak p 5 ≤ L 5 + 5 ∧ L 5 ≤ weak p 5 + 5 := by
  have lt : max (L 5) (weak p 5) < min (L 5) (weak p 5) + 6 := by
    by_contra! ge
    obtain ⟨h4,q,hq,pr,⟨C⟩⟩ := six_chart hp ge
    letI : Fact q.Prime := ⟨pr⟩
    obtain ⟨hl,hw⟩ := chart_transfer hq h4 C
    have high := hw p Fact.out hp
    have cases := (six hp ge).2
    omega
  omega

assert_kernel_only chart_transfer
assert_kernel_only distance_five
#print axioms Zakharov.Last.chart_transfer
#print axioms Zakharov.Last.distance_five
end Zakharov.Last
