import TetraStereo.Combinatorics.ShortExactLayerSplit
import TetraStereo.Combinatorics.ShortExactTriangle

/-!
# One split side and two full sides descend simultaneously

Choose the common frame on the split side. A silent support outside
it has a full basis of local readings. Each support consumes at most
three degrees, including those crossing the two layers.
-/
namespace Zakharov.Transport.Trio
open Finset Specialize.Triple EmptySimplexPacking
variable {ι K : Type} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem split_descent [DecidableEq ι] [Fintype ι] {B : ι → Fin 2 → ZMod p}
    {X : ι → E K} {T : Finset ι} (hp : 3 * 2 ^ Fintype.card ι < p)
    (h : Readout p (point B X)) (split : Split B X T)
    (cover : ∀ f, Silent B f → (∃ i j, f i ≠ f j) →
      (∀ i, f i ∈ T) ∨ ∃ R, Full B X R ∧ ∀ i, f i ∈ R) :
    ∃ U φ, Hollow p (projected B X U φ) := by
  obtain ⟨U,fu,keep⟩ := split.handles
  refine ⟨U,descend_cubic hp (fun S => ?_)⟩
  by_cases hv : ∃ v, Sums B X S v
  · obtain ⟨_,f,rfl,silent,mix,_⟩ := hv
    rcases cover f silent mix with inside|⟨R,full,inside⟩
    · exact (keep _ (image_subset_iff.mpr fun i _ => inside i)).cubic (seen h _)
    · exact full.cubic (image_subset_iff.mpr fun i _ => inside i) h fu
  · have empty : Handles p U (Sums B X S) :=
      .inr ⟨1,one_ne_zero,fun _ _ v h => (hv ⟨v,h⟩).elim⟩
    exact empty.cubic (seen h _)

theorem split_triangle {m : ℕ} {B : Configuration (Fin m) 2}
    (hp : 3 * 2 ^ m < p) (ht : Family.Plane.Triangle (fun i => B i 0) (fun i => B i 1))
    {X : Fin m → E K} (h : Readout p (point (reduce p B) X)) (k : Fin 3)
    (hweak : Split (reduce p B) X (side B k))
    (hfull : ∀ j, j ≠ k → Full (reduce p B) X (side B j)) : m ≤ weak p 5 := by
  obtain ⟨U,φ,hh⟩ := split_descent (by simpa using hp) h hweak (fun f hs _ => by
    obtain ⟨j,hj⟩ := confines ht f hs
    by_cases e : j = k
    · exact .inl (e ▸ hj)
    · exact .inr ⟨_,hfull j e,hj⟩)
  exact (Short.wSizes_iff Fact.out).mp ⟨_,hh⟩

assert_kernel_only split_descent
assert_kernel_only split_triangle
#print axioms Zakharov.Transport.Trio.split_triangle
end Zakharov.Transport.Trio
