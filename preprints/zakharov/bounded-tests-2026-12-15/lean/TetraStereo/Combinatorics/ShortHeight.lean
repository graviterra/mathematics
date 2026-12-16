import TetraStereo.Combinatorics.ShortReduction

/-!
# A coordinate bound for good primes, without a test-tree cutoff

On the exact support of any forbidden prime-field list, some integer
row in the saturated affine space must fail to reduce as an affine row.
Reducing the original coordinates therefore suffices. The number of
labels and the radii of the separating rows disappear from this bound.
-/

namespace Zakharov.Short
open EmptySimplexPacking Finset
open scoped Classical
variable {ι : Type} {d p H : ℕ} [Fact p.Prime]

private theorem divisible {X : ι → Fin d → ZMod p} {f : Fin p → ι}
    (hz : ∑ i, X (f i) = 0) {r : ι → ℤ} (ha : affine X r) :
    (p : ℤ) ∣ ∑ i, r (f i) := by
  obtain ⟨c,u,hu⟩ := ha
  have hx (k : Fin d) : ∑ i, X (f i) k = 0 := by
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hz k
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sum]
  simp only [hu, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, zero_add]
  rw [sum_comm]
  simp only [← mul_sum, hx, mul_zero, sum_const_zero]

/-- A failed reduction must lose an integral affine test on the list itself. -/
theorem lost_test {X : Configuration ι d} (hX : UnitConfig X) (f : Fin p → ι)
    (hz : ∑ i, reduce p X (f i) = 0) (hm : ∃ i j, f i ≠ f j) :
    ∃ S : Finset ι, (∀ i, i ∈ S ↔ ∃ j, f j = i) ∧
      ∃ r : ↥S → ℤ, affine (fun i : ↥S => fun j => (X i.val j : ℚ)) r ∧
        ¬ affine (reduce p (fun i : ↥S => X i.val)) r := by
  let S := univ.image f
  have hs (i : ι) : i ∈ S ↔ ∃ j, f j = i := by simp [S]
  let g : Fin p → ↥S := fun i => ⟨f i,(hs _).mpr ⟨i,rfl⟩⟩
  have gs : Function.Surjective g := by
    intro i
    obtain ⟨j,hj⟩ := (hs _).mp i.property
    exact ⟨j,Subtype.ext hj⟩
  obtain ⟨i,j,hij⟩ := hm
  letI : Nontrivial ↥S := ⟨⟨g i,g j,fun e => hij (congrArg Subtype.val e)⟩⟩
  let Y : Configuration ↥S d := fun i => X i.val
  have hY : UnitConfig Y := unit_reindex hX ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨t,_,A,_,hf,stop⟩ := rational_test hY le_rfl
  obtain ⟨w,_,hpos,mass,hw⟩ := ShortTarget.multiplicities g (Fact.out : p.Prime).pos
  refine ⟨S,hs,?_⟩
  by_contra! no
  apply stop
  refine ⟨w,fun i => (hpos i).mpr (gs i),mass,fun r hr => hw r ?_⟩
  have ha : affine (fun a j => (Y a j : ℚ)) r :=
    ShortTarget.affine_span (A.map (Int.castRingHom ℚ)) _ hf _ hr
  exact divisible (X := reduce p Y) (f := g) hz (no r ha)

/-- No uniform bound on the cardinality of the label type is required. -/
theorem good_axes {X : Configuration ι d} (hX : UnitConfig X)
    (b : Fin d → ℕ) (hb : ∀ j, 1 ≤ b j) (hc : ∀ i j, (X i j).natAbs ≤ b j)
    (hp : (d+1).factorial * (∏ j, b j) < p) : Hollow p (reduce p X) := by
  intro f hz i j
  by_contra he
  obtain ⟨S,_,r,ha,hn⟩ := lost_test hX f hz ⟨i,j,he⟩
  exact hn (affine_reduce_axes (fun a : ↥S => X a.val) b hb (fun a => hc a.val) hp r ha)

theorem good_prime {X : Configuration ι d} (hX : UnitConfig X)
    (hH : 1 ≤ H) (hc : ∀ i j, (X i j).natAbs ≤ H)
    (hp : (d+1).factorial * H^d < p) : Hollow p (reduce p X) :=
  good_axes hX (fun _ => H) (fun _ => hH) hc (by simpa using hp)

theorem height_lower {m : ℕ} {X : Configuration (Fin m) 5} (hX : UnitConfig X)
    (hH : 1 ≤ H) (hc : ∀ i j, (X i j).natAbs ≤ H)
    (hp : 720 * H^5 < p) : m ≤ weak p 5 :=
  le_csSup (wBounded Fact.out 5) (show m ∈ wSizes p 5 from
    ⟨reduce p X,good_prime hX hH hc (by simpa [show (5+1).factorial = 720 by decide] using hp)⟩)

assert_kernel_only lost_test
assert_kernel_only good_axes
assert_kernel_only good_prime
assert_kernel_only height_lower
#print axioms Zakharov.Short.good_axes
#print axioms Zakharov.Short.height_lower

end Zakharov.Short
