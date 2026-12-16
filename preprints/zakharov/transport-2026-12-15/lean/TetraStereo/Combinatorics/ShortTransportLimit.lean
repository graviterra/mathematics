import TetraStereo.Combinatorics.ShortTransportPair

/-!
# The first excluded size over algebraic numbers

A tree fitting 127 labels over the algebraic closure of the rationals
would specialize to a hollow configuration beyond the moment bound.
The transfer lemma uses the short row caps for this larger tree.
-/
namespace Zakharov.Transport
open Short

theorem impossible_127 (T : Tree 127 5 (Fin 127))
    (Y : Fin 127 → Fin 5 → AlgebraicClosure ℚ) (h : T.fits Y) : False := by
  obtain ⟨p,pr,hp,X,hX⟩ := specialize_sheet ((T.sheet_iff Y id).mpr h) (cost 127 5)
  letI : Fact p.Prime := ⟨pr⟩
  have hh := T.hollow X ((T.sheet_iff X id).mp hX) (by decide) hp
  have bound := ((wSizes_iff pr).mp ⟨X,hh⟩).trans (MomentFive.weak_bound_five pr)
  exact absurd bound (by decide)

variable {K F : Type} [Field K] [Field F]

set_option exponentiation.threshold 5400 in
private theorem fit_restriction {k : ℕ} {J : Type} [Fintype J]
    (X : Fin 127 → Fin 5 → K) (Y : Fin 127 → Fin 5 → F)
    (tr : ∀ (H : Type) [Fintype H] (f : H → Fin 127) (r : H → ℤ),
      (∀ i, (r i).natAbs ≤ 2^5370) → affine (X ∘ f) r → affine (Y ∘ f) r)
    (T : Tree 127 k J) (hk : k ≤ 5) (f : J → Fin 127)
    (hx : T.fits (X ∘ f)) : T.fits (Y ∘ f) := by
  induction T with
  | @node k t J _ A ht ha _ below ih =>
    rw [Tree.fits] at hx ⊢
    refine ⟨fun j => tr J f _ ?_ (hx.1 j),fun S => ih S (by omega) (f ∘ Subtype.val) (hx.2 S)⟩
    intro i
    cases j using Fin.cases with
    | zero =>
      change (A 0 i).natAbs ≤ _
      rw [ha.one]
      exact Nat.one_le_pow _ _ (by decide)
    | succ j =>
      have hb : cap 127 4 < 2^5370 := by decide +kernel
      exact (ha.small j i).trans ((box_mono le_rfl
        (cost_mono (by decide : 0 < 127) (show j.val ≤ 4 by omega))).trans hb.le)

theorem fit_127 (T : Tree 127 5 (Fin 127))
    (X : Fin 127 → Fin 5 → K) (Y : Fin 127 → Fin 5 → F) (hx : T.fits X)
    (tr : ∀ (H : Type) [Fintype H] (f : H → Fin 127) (r : H → ℤ),
      (∀ i, (r i).natAbs ≤ 2^5370) → affine (X ∘ f) r → affine (Y ∘ f) r) : T.fits Y :=
  fit_restriction X Y tr T le_rfl id hx

assert_kernel_only impossible_127
assert_kernel_only fit_127
end Zakharov.Transport
