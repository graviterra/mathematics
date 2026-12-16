import TetraStereo.Combinatorics.ShortExactGroupsIntrinsic

/-!
# Intrinsic maximal groups contain complete site fibers

When two labels have the same fixed image, splitting one positive
weight between them preserves all saturated averages, including
those recomputed on the enlarged group.
-/
namespace Zakharov.Transport.Plane
open Finset Short
variable {ι : Type} {P : ι → Fin 3 → ℤ} {S : Finset ι} {p : ℕ} [Fact p.Prime]

theorem fixed_eq (hp : 2^1048576 < p) (hb : ∀ i j, (P i j).natAbs ≤ 2^2685)
    {i j} (he : reduce p P i = reduce p P j) : P i = P j := by
  funext k
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (p : ℤ))
  · apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
    rw [Int.cast_sub,sub_eq_zero]
    exact congrFun he k
  · rw [Int.natAbs_natCast]
    refine (Int.natAbs_sub_le _ _).trans_lt ((Nat.add_le_add (hb i k) (hb j k)).trans_lt ?_)
    have sm : (2:ℕ)^2685 + 2^2685 ≤ 2^3000 := by decide +kernel
    exact sm.trans_lt ((Last.power (by decide : 3000 ≤ 1048576)).trans_lt hp)

theorem Intrinsic.insert_same [DecidableEq ι] (hs : Intrinsic P S)
    (i : S) {j : ι} (hj : j ∉ S) (he : P i.val = P j) : Intrinsic P (insert j S) := by
  obtain ⟨w,hw,hm,hi⟩ := hs
  let e := subtypeInsertEquivOption hj
  let v (o : Option S) := o.elim (w i / 2) (fun k => w k - if k = i then w i / 2 else 0)
  have pos (o) : 0 < v o := by
    cases o with
    | none => exact half_pos (hw i)
    | some k =>
      change 0 < w k - (if k = i then w i / 2 else 0)
      by_cases hk : k = i
      · subst k
        rw [if_pos rfl]
        linarith [hw i]
      · rw [if_neg hk,sub_zero]
        exact hw k
  have move (f : ↥(insert j S) → ℝ) (eq : f (e.symm none) = f (e.symm (some i))) :
      ∑ k, v (e k) * f k = ∑ k, w k * f (e.symm (some k)) := by
    rw [← Equiv.sum_comp e.symm]
    simp only [Equiv.apply_symm_apply,Fintype.sum_option,v,Option.elim_none,Option.elim_some,
      sub_mul,ite_mul,zero_mul,sum_sub_distrib,eq]
    simp
  refine ⟨fun k => v (e k),fun k => pos _,?_,fun r hr => ?_⟩
  · simpa using (move (fun _ => 1) rfl).trans (by simpa using hm)
  · obtain ⟨c,u,eq⟩ := hr
    have er : (r (e.symm none) : ℚ) = (r (e.symm (some i)) : ℚ) := by
      rw [eq,eq]
      change c + (∑ k, u k * (P j k : ℚ)) = c + (∑ k, u k * (P i.val k : ℚ))
      rw [he]
    have er' : r (e.symm none) = r (e.symm (some i)) := Int.cast_injective er
    rw [move (fun k => (r k : ℝ)) (by simp only [er'])]
    exact hi (fun k => r (e.symm (some k))) ⟨c,u,fun k => eq (e.symm (some k))⟩

theorem saturated_intrinsic (hp : 2^1048576 < p)
    (hb : ∀ i j, (P i j).natAbs ≤ 2^2685) :
    Saturated (reduce p P) (MaxGroup P) := by
  classical
  intro T hT i hi j eq
  by_contra hj
  have h := hT.2.1.insert_same ⟨i,hi⟩ hj (fixed_eq hp hb eq)
  exact hj ((hT.2.2 _ h (subset_insert _ _)) ▸ mem_insert_self j T)

assert_kernel_only fixed_eq
assert_kernel_only Intrinsic.insert_same
assert_kernel_only saturated_intrinsic
#print axioms Zakharov.Transport.Plane.saturated_intrinsic
end Zakharov.Transport.Plane
