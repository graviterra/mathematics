import TetraStereo.Combinatorics.ShortLinkRebuild
import TetraStereo.Combinatorics.ShortLinkBasis
import TetraStereo.Combinatorics.ShortLinkRough

/-!
# A single integer configuration works outside a short interval

Any large prime witness above both the binary-product lower bound
and the residual interval gives a common integral model. This includes
the exceptional chart at size 48, via its bounded kernel.
-/
namespace Zakharov.Link
open Last Short Family EmptySimplexPacking
open scoped Classical

variable {p m n : ℕ}

/-- One choice of integer points works simultaneously at all indicated moduli. -/
def Common (m : ℕ) : Prop :=
  ∃ X : Configuration (Fin m) 5, UnitConfig X ∧ ∀ n, Large n → Hollow n (reduce n X)

noncomputable def base : ℕ := max 42 (2 * L 4)

/-- Candidate sizes for the five-dimensional comparison. -/
def Possible (m : ℕ) : Prop :=
  base < m ∧ m ≤ base + 5 ∧ m ≤ 53 ∧ 3*m ≤ 62 + 4*L 4

private abbrev Lines :=
  {q : Face.I × Face.I × Face.I × Face.I // Face.Distinct q.1 q.2.1 q.2.2.1 q.2.2.2}

theorem chart_common [Fact p.Prime] (hp : 2^1048576 < p) (h4 : L 4 = 21) (C : ChartLift p 48) :
    Common 48 := by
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
  obtain ⟨F,hb,hs⟩ := small_kernel A ha.1
  obtain ⟨Y,_,hy,good⟩ := rebuild hp C.hollow ha F hb hs
  exact ⟨Y,hy,good⟩

theorem common_prime [Fact p.Prime] (hp : 2^1048576 < p)
    (large : base < m) (outside : ¬ Possible m) (hm : m ∈ wSizes p 5) : Common m := by
  obtain ⟨X,hX⟩ := hm
  have b : 42 < m := lt_of_le_of_lt (le_max_left _ _) large
  have c : 2 * L 4 < m := lt_of_le_of_lt (le_max_right _ _) large
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have cap := ((wSizes_iff Fact.out).mp ⟨X,hX⟩).trans (MomentFive.weak_bound_five Fact.out)
  obtain ⟨t,ht,A,h⟩ := prime_root (d:=4) le_rfl cap hp hX
  by_cases hi : 4 ≤ t
  · obtain ⟨Y,hy,hY⟩ := compress_prime (d:=4) le_rfl (by simpa) hp hX
      (h.frameP le_rfl hp ht hi)
    exact ⟨Y,hY,fun _ => small_reduce hy hY le_rfl⟩
  have prof := profile_prime hp b c hX h (by omega)
  have high : base + 6 ≤ m := by
    by_contra! lo
    exact outside ⟨large, by omega, prof.bound c b, (prof.window c b).2.1⟩
  unfold base at high
  obtain ⟨rfl,h4,rfl,_⟩ := prof.six (by omega) (by omega)
  obtain ⟨C⟩ := chart_at_six hp h4 hX h
  exact chart_common hp h4 C

theorem common_lattice (large : base < m) (outside : ¬ Possible m)
    (hm : m ∈ lSizes 5) : Common m := by
  obtain ⟨X,hX⟩ := hm
  obtain ⟨M,hM⟩ := eventual_reduction hX
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max M (2^1048576 + 1))
  letI : Fact p.Prime := ⟨pr⟩
  exact common_prime (p:=p) (by omega) large outside ⟨_,hM p (by omega) pr⟩

assert_kernel_only chart_common
assert_kernel_only common_prime
assert_kernel_only common_lattice
#print axioms Zakharov.Link.common_prime
end Zakharov.Link
