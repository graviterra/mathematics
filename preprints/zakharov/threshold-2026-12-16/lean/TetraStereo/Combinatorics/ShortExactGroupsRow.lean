import TetraStereo.Combinatorics.ShortExactGroupsSaturated

/-!
# A new short row on each intrinsic group

Rerun the bounded terminal test on the group itself. Some row must
lie outside the rational affine span of its fixed sites. Its bounded
entries prevent the extra direction being lost after reduction.
-/
namespace Zakharov.Transport.Plane
open Finset Short
variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    {P : ι → Fin 3 → ℤ} {S : Finset ι} {X : ι → Fin 2 → K}

theorem Intrinsic.new_row (hs : Intrinsic P S) (hn : Nontrivial (↥S))
    (hp : 2^1048576 < p) (hi : S.card ≤ 126) {Y : ι → Fin 5 → K}
    (h : Readout p Y) :
    ∃ r : S → ℤ, (∀ i, (r i).natAbs ≤ 2^2685) ∧
      affine (Y ∘ Subtype.val) r ∧ ¬ affine (fun i j => (P i.val j : ℚ)) r := by
  letI := hn
  let e : S ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨T,fit⟩ := tree_of_readout hp (by rw [Fintype.card_coe]; exact hi) (h.restrict e)
  cases T with
  | @node k t _ _ A ht ha stop _ =>
    rw [Tree.fits] at fit
    have bound (j i) : (A.row j i).natAbs ≤ 2^2685 := by
      cases j using Fin.cases with
      | zero =>
        rw [Matrix.row_apply,ha.one]
        decide +kernel
      | succ j =>
        have hb : cap 126 4 < 2^2685 := by decide +kernel
        exact (ha.small j i).trans ((box_mono le_rfl
          (cost_mono (by decide : 0 < 126) (show j.val ≤ 4 by omega))).trans hb.le)
    by_contra! none
    obtain ⟨w,pos,one,hw⟩ := hs
    apply stop
    refine ⟨w,pos,one,fun r hr => hw r ?_⟩
    exact ShortTarget.affine_span (A.map (Int.castRingHom ℚ)) _
      (fun j => none _ (bound j) (fit.1 j)) _ hr

omit [Algebra (ZMod p) K] in
theorem short_affine_lift [Fintype ι] (hp : 2^1048576 < p)
    (hb : ∀ i j, (P i j).natAbs ≤ 2^2685)
    {r : ι → ℤ} (hr : ∀ i, (r i).natAbs ≤ 2^2685) (hf : affine (reduce p P) r) :
    affine (fun i j => (P i j : ℚ)) r := by
  let A : Matrix ι (Option (Fin 3)) ℤ := Matrix.of fun i j => j.elim 1 (P i)
  have bound (i j) : (A i j).natAbs ≤ 2^2685 := by
    cases j with
    | none => exact (by decide +kernel : (1:ℤ).natAbs ≤ 2^2685)
    | some k => exact hb i k
  obtain ⟨c,u,hu⟩ := hf
  obtain ⟨v,hv⟩ := (Last.system_iff hp A (by simp) bound r hr).mp
    ⟨fun j => j.elim c u,fun i => by
      simpa [A,Fintype.sum_option,reduce,mul_comm] using (hu i).symm⟩
  exact ⟨v none,fun i => v (some i),fun i => by
    simpa [A,Fintype.sum_option,mul_comm] using (hv i).symm⟩

theorem new_direction (hp : 2^1048576 < p)
    (hb : ∀ i j, (P i j).natAbs ≤ 2^2685)
    {r : S → ℤ} (hr : ∀ i, (r i).natAbs ≤ 2^2685)
    (hf : affine (point (reduce p P) X ∘ Subtype.val) r)
    (ne : ¬ affine (fun i j => (P i.val j : ℚ)) r) :
    ∃ u, u ≠ 0 ∧ On (reduce p P) X S u := by
  obtain ⟨c,t,ht⟩ := hf
  let u (j : Fin 2) := t (Fin.natAdd 3 j)
  let v (j : Fin 3) := t (Fin.castAdd 2 j)
  have e (i : S) : (r i : K) = c +
      (∑ j, v j * algebraMap (ZMod p) K (reduce p P i.val j)) + pair u (X i.val) := by
    rw [ht,Fin.sum_univ_add (a:=3) (b:=2)]
    simp [point,pair,u,v,Fin.sum_univ_two,add_assoc]
  refine ⟨u,?_,?_⟩
  · intro zero
    apply ne
    apply short_affine_lift (P:=fun i : S => P i.val) hp (fun i => hb i.val) hr
    apply affine_descent (fun (i : S) j => algebraMap (ZMod p) K (reduce p P i.val j))
      _ (fun _ _ => rfl)
    exact ⟨c,v,fun i => by simpa [zero,pair] using e i⟩
  · intro f hf hz
    let R (i : Fin p) : ZMod p := (r ⟨f i,hf i⟩ : ZMod p)
    have he := Ray.read_sum (x:=fun i => pair u (X i)) (a:=1) (c:=c) (v:=v) (r:=R)
      hz (fun i => by simpa [R] using e ⟨f i,hf i⟩)
    rw [one_mul,pair_sum] at he
    exact ⟨_,he.symm⟩

theorem MaxGroup.on [Fintype ι] (hs : MaxGroup P S) (hp : 2^1048576 < p)
    (hi : Fintype.card ι ≤ 126) (hb : ∀ i j, (P i j).natAbs ≤ 2^2685)
    (h : Readout p (point (reduce p P) X)) :
    ∃ u, u ≠ 0 ∧ On (reduce p P) X S u := by
  obtain ⟨r,hr,hf,ne⟩ := hs.2.1.new_row hs.1 hp ((card_le_univ S).trans hi) h
  exact new_direction hp hb hr hf ne

assert_kernel_only Intrinsic.new_row
assert_kernel_only short_affine_lift
assert_kernel_only new_direction
assert_kernel_only MaxGroup.on
#print axioms Zakharov.Transport.Plane.MaxGroup.on
end Zakharov.Transport.Plane
