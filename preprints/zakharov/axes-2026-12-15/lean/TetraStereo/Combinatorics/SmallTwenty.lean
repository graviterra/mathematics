import TetraStereo.Combinatorics.EdelOdd

/-!
# A twenty-point slice of Edel's construction in dimension four

For the first six triples in Edel's table, precisely the two outer choices
of the first coordinate have second coordinate zero. For each of the last
eight triples it is the middle choice. Deleting the zero coordinate preserves
the intrinsic condition and the modular condition for every odd modulus.
-/

namespace Zakharov
namespace Twenty

def label (i : Fin 20) : Edel.I :=
  if h : i.val < 6 then (0, ⟨i.val, by omega⟩)
  else (if i.val < 12 then 2 else 1, ⟨i.val - 6, by omega⟩)

private theorem inj : ∀ i j, label i = label j → i = j := by
  decide +kernel

theorem zero : ∀ i, Edel.coords (label i) 1 = 0 := by
  decide +kernel

def point (i : Fin 20) (k : Fin 4) : ℤ :=
  Edel.coords (label i) (if k = 0 then 0 else k.succ)

theorem unit : UnitConfig point := by
  intro w hw
  apply unit_reindex Edel.unit ⟨label, fun {_ _} => inj _ _⟩ w
  rintro ⟨_|_|_|_|_|_, hk⟩
  · exact hw 0
  · exact (w.constant 0).congr (fun i => (zero (w.left i)).symm)
  · exact hw 1
  · exact hw 2
  · exact hw 3
  · omega

theorem labels {p : ℕ} (hp : p % 2 = 1) : 20 ∈ wSizes p 4 := by
  refine ⟨reduce p point, ?_⟩
  intro f hf i j
  apply inj
  apply Edel.Modular.hollow hp (label ∘ f) _ i j
  funext k
  simp only [Finset.sum_apply, Pi.zero_apply, reduce, Function.comp_apply]
  have h (l : Fin 4) := congrFun hf l
  simp only [Finset.sum_apply, Pi.zero_apply, reduce] at h
  rcases k with ⟨_|_|_|_|_|_, hk⟩
  · exact h 0
  · simp [zero]
  · exact h 1
  · exact h 2
  · exact h 3
  · omega

end Twenty

theorem twenty : 20 ≤ L 4 :=
  le_csSup (lBounded 4) (show 20 ∈ lSizes 4 from ⟨_, Twenty.unit⟩)

assert_kernel_only Twenty.unit
assert_kernel_only Twenty.labels
assert_kernel_only twenty

end Zakharov
