import TetraStereo.Combinatorics.ShortLinkDivisor

/-!
# Divisibility of integral affine tests suffices at composite lengths

Restrict a mixed list to its exact support. If every integral reading in
the rational affine space sums to a multiple of the length, the positive
multiplicities contradict the terminal test for that support.
-/
namespace Zakharov.Link
open EmptySimplexPacking Finset
open scoped Classical

theorem lift_test {ι : Type} {d n : ℕ} (hn : 0 < n) {X : Configuration ι d}
    (hX : UnitConfig X) (h : ∀ (S : Finset ι) (g : Fin n → ↥S) (r : Row ↥S),
      (∑ i, reduce n X (g i).val) = 0 →
      Short.affine (fun i : ↥S => fun j => (X i.val j : ℚ)) r →
      (n:ℤ) ∣ ∑ i, r (g i)) : Hollow n (reduce n X) := by
  intro f hz i j
  by_contra hij
  let S := univ.image f
  have hs (a : ι) : a ∈ S ↔ ∃ k, f k = a := by simp [S]
  let g : Fin n → ↥S := fun k => ⟨f k,(hs _).mpr ⟨k,rfl⟩⟩
  have gs : Function.Surjective g := by
    intro a
    obtain ⟨k,hk⟩ := (hs _).mp a.property
    exact ⟨k,Subtype.ext hk⟩
  letI : Nontrivial ↥S := ⟨⟨g i,g j,fun e => hij (congrArg Subtype.val e)⟩⟩
  let Y : Configuration ↥S d := fun a => X a.val
  have hY : UnitConfig Y := unit_reindex hX ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨_,_,A,_,hf,stop⟩ := Short.rational_test hY le_rfl
  obtain ⟨w,_,hpos,mass,hw⟩ := ShortTarget.multiplicities g hn
  apply stop
  refine ⟨w,fun a => (hpos a).mpr (gs a),mass,fun r hr => hw r (h S g r hz ?_)⟩
  exact ShortTarget.affine_span (A.map (Int.castRingHom ℚ)) _ hf _ hr

assert_kernel_only lift_test
#print axioms Zakharov.Link.lift_test
end Zakharov.Link
