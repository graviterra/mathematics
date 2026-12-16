import TetraStereo.Combinatorics.SmallTwenty

/-!
# The nine-point section of the twenty-point slice

Impose x + z + u − v = 1 inside the slice y = 0 and retain x, z, u.
At any odd modulus p, a zero sum of p retained triples therefore also
has zero v sum. This recovers the lower witness in dimension three
directly from the same five-dimensional construction.
-/

namespace Zakharov.NineSlice

open Finset

def label (i : Fin 9) : Edel.I :=
  Twenty.label (([3,7,8,10,11,14,16,17,19] : List (Fin 20)).getD i.val 0)

private theorem inj : ∀ i j, label i = label j → i = j := by
  decide +kernel

theorem equations : ∀ i, Edel.y (label i) = 0 ∧
    Edel.v₃ (label i) = Edel.x (label i) + Edel.z (label i) + Edel.u₃ (label i) - 1 := by
  decide +kernel

def point (i : Fin 9) (k : Fin 3) : ℤ :=
  [Edel.x (label i), Edel.z (label i), Edel.u₃ (label i)].getD k.val 0

theorem labels {p : ℕ} (hp : p % 2 = 1) : 9 ∈ wSizes p 3 := by
  refine ⟨reduce p point, ?_⟩
  intro f hf i j
  apply inj
  apply Edel.Modular.hollow hp (label ∘ f) _ i j
  funext k
  simp only [Finset.sum_apply, Pi.zero_apply, reduce, Function.comp_apply]
  have h (l : Fin 3) := congrFun hf l
  simp only [Finset.sum_apply, Pi.zero_apply, reduce] at h
  have hx : ∑ a, (Edel.x (label (f a)) : ZMod p) = 0 := h 0
  have hz : ∑ a, (Edel.z (label (f a)) : ZMod p) = 0 := h 1
  have hu : ∑ a, (Edel.u₃ (label (f a)) : ZMod p) = 0 := h 2
  rcases k with ⟨_|_|_|_|_|_, hk⟩
  · exact hx
  · change ∑ a, (Edel.y (label (f a)) : ZMod p) = 0
    simp [fun t => (equations t).1]
  · exact hz
  · exact hu
  · change ∑ a, (Edel.v₃ (label (f a)) : ZMod p) = 0
    simp [fun t => (equations t).2, sum_sub_distrib, sum_add_distrib, hx, hz, hu,
      nsmul_eq_mul]
  · omega

assert_kernel_only labels

end Zakharov.NineSlice
