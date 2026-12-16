import TetraStereo.Combinatorics.GeoPlane
import TetraStereo.Combinatorics.WideFibers

/-!
# The rank-two reduction for recurring families

Lower-dimensional stabilization rules out both very small projected
images and projections admitting a two-level row.
-/
namespace Zakharov.Family
open Filter Finset Plane
open scoped Classical
variable {e d n : ℕ}

theorem Base.affine {k : ℕ} {f : Family d n} (B : Base f k) (a : Fin k → ℤ) (c : ℤ) :
    f.Global (fun i => c + ∑ l, a l * B.b l i) := by
  have ha (S : Finset (Fin k)) : f.Global (fun i => ∑ l ∈ S, a l * B.b l i) := by
    induction S using Finset.induction_on with
    | empty => simpa using f.const_global 0
    | @insert l S hl ih =>
      simpa [sum_insert hl,Global] using linear (B.mem l) ih (a l) 1
  simpa [Global] using linear (f.const_global c) (ha univ) 1 1

theorem Base.no_two_of_double {k : ℕ} {f : Family (d+1) n} (B : Base f k) (st : Stabilizes d)
    (hn : 2*L d < n) (a : Fin k → ℤ) (ha : ∃ l, a l ≠ 0) (c p q : ℤ) :
    ¬ ∀ i, c + ∑ l, a l * B.b l i = p ∨ c + ∑ l, a l * B.b l i = q := by
  intro h
  let r := fun i => c + ∑ l, a l * B.b l i
  have hr : f.Global r := B.affine a c
  have hn' : 0 < n := by omega
  let i : Fin n := ⟨0,hn'⟩
  have ne : ∃ j, r i ≠ r j := by
    by_contra! he
    obtain ⟨l,hl⟩ := ha
    obtain ⟨j,free,hz⟩ := (B.free.and (f.eventually_ne hl)).exists
    apply hz
    apply (free ((c:ZMod (f.p j)) - r i) (fun t => a t) ?_).2 l
    intro s
    rw [he s]
    simp only [r,Int.cast_add,Int.cast_sum,Int.cast_mul]
    ring
  obtain ⟨j,hj⟩ := ne
  refine hn.not_ge (f.two_levels st hr hj ?_)
  intro k
  change r k = r i ∨ r k = r j
  change ∀ i, r i = p ∨ r i = q at h
  have := h i
  have := h j
  have := h k
  omega

theorem Base.no_two {k : ℕ} {f : Family (d+1) n} (B : Base f k) (st : Stabilizes d)
    (hn : L (d+1) < n) (a : Fin k → ℤ) (ha : ∃ l, a l ≠ 0) (c p q : ℤ) :
    ¬ ∀ i, c + ∑ l, a l * B.b l i = p ∨ c + ∑ l, a l * B.b l i = q :=
  B.no_two_of_double st ((dimension_step d).trans_lt hn) a ha c p q

theorem Base.wide_of_double {f : Family (d+1) n} (B : Base f 2) (st : Stabilizes d)
    (hn : 2*L d < n) : Wide (B.b 0) (B.b 1) := by
  intro a c hnz p q h
  refine B.no_two_of_double st hn ![a,c] ?_ 0 p q ?_
  · exact hnz.elim (fun ha => ⟨0,ha⟩) (fun hc => ⟨1,hc⟩)
  · simpa [Fin.sum_univ_two] using h

theorem Base.wide {f : Family (d+1) n} (B : Base f 2) (st : Stabilizes d)
    (hn : L (d+1) < n) : Wide (B.b 0) (B.b 1) :=
  B.wide_of_double st ((dimension_step d).trans_lt hn)

theorem Base.triangle {f : Family (2+e) n} (B : Base f 2) (s : Stabilizes e)
    (st : Stabilizes (e+1)) (hn : L (2+e) < n) :
    ∃ x y, Frame (B.b 0) (B.b 1) x y ∧ Triangle x y ∧ Midpoints x y := by
  have hw : Wide (B.b 0) (B.b 1) := by
    rw [Nat.add_comm 2 e] at hn
    revert f
    rw [Nat.add_comm 2 e]
    intro f B
    exact B.wide st hn
  letI : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have := L_positive (2+e); simp; omega)
  exact Plane.classify B.b B.hollow (B.site_bound s hn) hw

assert_kernel_only Base.affine
assert_kernel_only Base.no_two_of_double
assert_kernel_only Base.wide_of_double
assert_kernel_only Base.no_two
assert_kernel_only Base.wide
assert_kernel_only Base.triangle
end Zakharov.Family
