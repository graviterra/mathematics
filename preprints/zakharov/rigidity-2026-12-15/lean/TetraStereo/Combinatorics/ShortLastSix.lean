import TetraStereo.Combinatorics.ShortLastLines
import TetraStereo.Combinatorics.SmallTriangleModel
import TetraStereo.Combinatorics.ShortLastFive

/-!
# The only possible gap of six has a uniform tetrahedral projection

The two directions have different consequences. In the upward direction
the lift occurs at the offending prime. In the downward direction the
integral witness specializes at arbitrarily large auxiliary primes.
-/
namespace Zakharov.Last
open Cover Family EmptySimplexPacking Short

/-- Sixteen occupied sites with three labels each in a common transverse plane.
`Y` gives the last three barycentric entries of a site of total weight three. -/
def UniformLift (p : ℕ) : Prop :=
  ∃ Y : Configuration (Fin 48) 3, ∃ Z : Fin 48 → Fin 2 → ZMod p,
    Hollow p (fun i => Fin.append (Z i) (fun j => (Y i j : ZMod p))) ∧
    (∀ a, Y a ∈ Ten.model7) ∧
    ∀ i j k l : Face.I, Face.Distinct i j k l →
      pop Y (Tetra.tail (vertex i)) = 0 ∧ pop Y (Tetra.tail (along i j)) = 3 ∧
        pop Y (Tetra.tail (center i)) = 3

variable {p : ℕ} [Fact p.Prime]

theorem uniform (hp : 2^1048576 < p) (h4 : L 4 = 21) (C : ChartLift p 48) :
    UniformLift p :=
  ⟨C.Y,C.Z,C.hollow,C.mem,fun _ _ _ _ hd =>
    triangle_model C.flats C.pull C.mem rfl h4.le (C.line hp) hd⟩

private theorem rigid_root (hp : 2^1048576 < p) (h4 : L 4 = 21)
    {X : Fin 48 → Fin 5 → ZMod p} (hX : Hollow p X)
    {A : Matrix (Fin (3+1)) (Fin 48) ℤ} (h : Root X A) : UniformLift p := by
  obtain ⟨C⟩ := chart_at_six hp h4 hX h
  exact uniform hp h4 C

/-- At the original prime, every intervening size also supplies a nonzero
obstruction divisible by the prime. -/
theorem up_six (hp : 2^1048576 < p) (h : L 5 + 6 ≤ weak p 5) :
    L 4 = 21 ∧ L 5 = 42 ∧ weak p 5 = 48 ∧ UniformLift p ∧
      ∀ m : ℕ, 43 ≤ m → m ≤ 48 → Short.obstruction m ≠ 0 ∧ p ∣ Short.obstruction m := by
  obtain ⟨h4,cases⟩ := six hp (by omega)
  obtain ⟨lo,hi⟩ := (show L 5 = 42 ∧ weak p 5 = 48 by omega)
  obtain ⟨X,hX⟩ := (wSizes_iff (Fact.out : p.Prime)).mpr hi.ge
  have narrow := up hp (by rw [lo]; decide) hX
  obtain ⟨t,ht,A,ha⟩ := narrow.2.1
  have ht' := ((narrow.2.2 t ht A ha).six (by omega) le_rfl).1
  subst t
  refine ⟨h4,lo,hi,rigid_root hp h4 hX ha,fun m hm hm' => ?_⟩
  exact (upward_each hp (lo.trans_lt hm) (hm'.trans hi.ge)).2

theorem down_six (hp : 2^1048576 < p) (h : weak p 5 + 6 ≤ L 5) :
    L 4 = 21 ∧ weak p 5 = 42 ∧ L 5 = 48 ∧
      ∀ M : ℕ, ∃ q > M, q.Prime ∧ UniformLift q := by
  obtain ⟨h4,cases⟩ := six hp (by omega)
  obtain ⟨hi,lo⟩ := (show L 5 = 48 ∧ weak p 5 = 42 by omega)
  obtain ⟨X,hX⟩ := lSizes_iff.mpr hi.ge
  have narrow := down hp (by rw [lo]; decide) hX
  obtain ⟨t,ht,A,ha⟩ := narrow.2.1
  have ht' := ((narrow.2.2 t ht A ha).six (by omega) le_rfl).1
  subst t
  refine ⟨h4,lo,hi,fun M => ?_⟩
  obtain ⟨q,hq,pr,Y,hY,hY'⟩ := ha.specialize (max M (2^1048576)) hX
  exact ⟨q,(le_max_left _ _).trans_lt hq,pr.out,
    rigid_root ((le_max_right _ _).trans_lt hq) h4 hY hY'⟩

theorem within_five (hp : 2^1048576 < p) (h : L 4 ≠ 21 ∨ (L 5 ≠ 42 ∧ L 5 ≠ 48)) :
    weak p 5 ≤ L 5 + 5 ∧ L 5 ≤ weak p 5 + 5 := by
  have lt : max (L 5) (weak p 5) < min (L 5) (weak p 5) + 6 := by
    by_contra! ge
    have := six hp ge
    omega
  omega

theorem within_five_of_exclusion (hp : 2^1048576 < p)
    (exclude : ∀ q > 2^1048576, q.Prime → ¬ UniformLift q) :
    weak p 5 ≤ L 5 + 5 ∧ L 5 ≤ weak p 5 + 5 := by
  have lt : max (L 5) (weak p 5) < min (L 5) (weak p 5) + 6 := by
    by_contra! ge
    obtain ⟨h4,q,hq,pr,⟨C⟩⟩ := six_chart hp ge
    letI : Fact q.Prime := ⟨pr⟩
    exact exclude q hq pr (uniform hq h4 C)
  omega

assert_kernel_only uniform
assert_kernel_only up_six
assert_kernel_only down_six
assert_kernel_only within_five
assert_kernel_only within_five_of_exclusion
#print axioms Zakharov.Last.up_six
#print axioms Zakharov.Last.down_six
end Zakharov.Last
