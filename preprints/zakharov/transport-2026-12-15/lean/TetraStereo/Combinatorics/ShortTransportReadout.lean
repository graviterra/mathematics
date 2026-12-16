import TetraStereo.Combinatorics.ShortTransportPair

/-!
# Prime-field readouts of configurations in an extension field

A mixed list has a prime-valued affine reading with nonzero sum.
If all short rows sum to zero at a node, their values in the prime
field itself give a probability vector supported on a child.
-/
namespace Zakharov.Transport
open Short Finset

variable {ι : Type} {K : Type} [Field K]

def Readout (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (X : ι → Fin 5 → K) : Prop :=
  ∀ f : Fin p → ι, (∃ i j, f i ≠ f j) → ∃ r : Fin p → ZMod p,
    (∃ c : K, ∃ u : Fin 5 → K, ∀ i, algebraMap (ZMod p) K (r i) =
      c + ∑ j, u j * X (f i) j) ∧ ∑ i, r i ≠ 0

variable [Fintype ι] {p n k : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem readout_of_cost (T : Tree n k ι) {X : ι → Fin 5 → K} (ht : T.fits X)
    (hn : 0 < n) (hp : cost n k < p) : Readout p X := by
  induction T with
  | @node k t ι _ A ht' ha _ below ih =>
    rw [Tree.fits] at ht
    intro f mixed
    let Y (i : ι) (j : Fin (t+1)) := (A j i : ZMod p)
    by_cases hz : ∑ i, Y (f i) = 0
    · have aff (j) : affine Y (A.row j) :=
        ⟨0,fun l => if l = j then 1 else 0,fun i => by simp [Y,Matrix.row]⟩
      obtain ⟨w,hpos,hm,hi,hs⟩ := ShortMass.prime ha ((cost_mono hn ht').trans_lt hp)
        Y aff f hz
      obtain ⟨S,hS⟩ := descend hpos hm hi f mixed hs
      apply ih S (ht.2 S) ((cost_mono hn (Nat.le_succ k)).trans_lt hp)
        (fun a => ⟨f a,hS a⟩)
      obtain ⟨i,j,ne⟩ := mixed
      exact ⟨i,j,fun h => ne (congrArg Subtype.val h)⟩
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
      obtain ⟨c,u,hu⟩ := ht.1 j
      refine ⟨fun i => Y (f i) j,⟨c,u,fun i => ?_⟩,by simpa [sum_apply] using hj⟩
      unfold Y
      rw [map_intCast]
      exact hu (f i)

theorem readout_of_tree {X : ι → Fin 5 → K} (hp : 2^1048576 < p)
    (T : Tree 126 5 ι) (ht : T.fits X) : Readout p X :=
  readout_of_cost T ht (by decide) (Last.small_cost_prime hp (by decide))

assert_kernel_only readout_of_cost
assert_kernel_only readout_of_tree
#print axioms Zakharov.Transport.readout_of_tree
end Zakharov.Transport
