import TetraStereo.Combinatorics.ShortDescentSupports

/-!
# Two independent readings give a two-vector certificate

In the frame given by the readings the two entries of every silent
sum on the support belong to the prime field. Transport the two
basis columns into any desired invertible frame by Cramer's rule.
-/
namespace Zakharov.Transport.Plane

variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
  {B : ι → Fin 3 → ZMod p} {X : ι → Fin 2 → K} {S : Finset ι} {u v : Fin 2 → K}

theorem thin (hu : On B X S u) (hv : On B X S v) (hd : wedge u v ≠ 0)
    (U : Fin 2 → Fin 2 → K) (hU : wedge (U 0) (U 1) ≠ 0) :
    ∃ z w : Fin 2 → K, wedge z w ≠ 0 ∧ ∀ f : Fin p → ι,
      (∀ i, f i ∈ S) → Silent B f → ∃ a b : ZMod p, ∀ j,
        pair (U j) (total X f) = a • z j + b • w j := by
  let z (j : Fin 2) := wedge (U j) v / wedge u v
  let w (j : Fin 2) := wedge u (U j) / wedge u v
  have hdet : wedge z w = wedge (U 0) (U 1) / wedge u v := by
    change z 0 * w 1 - z 1 * w 0 = _
    unfold z w
    field_simp
    unfold wedge
    ring
  refine ⟨z,w,hdet ▸ ?_,fun f hf hs => ?_⟩
  · exact div_ne_zero hU hd
  · obtain ⟨a,ha⟩ := hu f hf hs
    obtain ⟨b,hb⟩ := hv f hf hs
    refine ⟨a,b,fun j => ?_⟩
    rw [Algebra.smul_def,Algebra.smul_def,← ha,← hb]
    unfold z w
    field_simp
    unfold wedge pair
    ring

assert_kernel_only thin
#print axioms Zakharov.Transport.Plane.thin
end Zakharov.Transport.Plane
