import TetraStereo.Combinatorics.ShortTransportReadout
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A simultaneous prime-field projection

A single linear functional can be chosen nonzero on as many as p
prescribed nonzero vectors. Inserting one vector leaves at most
p − 1 old vectors, each ruling out at most one scalar on a line.
-/
namespace Zakharov.Transport
open Finset

variable {p : ℕ} [Fact p.Prime]

theorem avoid_vectors {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (s : Finset V) (hcard : s.card ≤ p) (hne : ∀ x ∈ s, x ≠ 0) :
    ∃ f : V →ₗ[ZMod p] ZMod p, ∀ x ∈ s, f x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x t hx ih =>
    rw [card_insert_of_notMem hx] at hcard
    obtain ⟨f,hf⟩ := ih (by omega) (fun y hy => hne y (mem_insert_of_mem hy))
    by_cases hz : f x = 0
    · obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero (ZMod p)
        (hne x (mem_insert_self x t))
      have hlt : (t.image fun y => -g y / f y).card < (univ : Finset (ZMod p)).card := by
        rw [card_univ, ZMod.card]
        exact lt_of_le_of_lt card_image_le hcard
      obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hlt
      refine ⟨g + a • f, fun y hy => ?_⟩
      rcases mem_insert.mp hy with rfl | hyt
      · simpa [hz] using hg
      · intro h
        change g y + a * f y = 0 at h
        exact ha (mem_image.mpr ⟨y,hyt, (div_eq_iff (hf y hyt)).mpr
          (eq_neg_of_add_eq_zero_right h).symm⟩)
    · exact ⟨f, by simpa [hz] using hf⟩

theorem avoid_nonzero {K : Type*} [Field K] [Algebra (ZMod p) K]
    (s : Finset K) (hcard : s.card < p) (hne : ∀ x ∈ s, x ≠ 0) :
    ∃ f : K →ₗ[ZMod p] ZMod p, ∀ x ∈ s, f x ≠ 0 :=
  avoid_vectors s hcard.le hne

assert_kernel_only avoid_vectors
assert_kernel_only avoid_nonzero
#print axioms Zakharov.Transport.avoid_nonzero
end Zakharov.Transport
