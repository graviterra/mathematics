import TetraStereo.Combinatorics.ShortExactCapsModelsCentre

/-!
# A distinct forced support on every simplex facet

Assign a group to a whole intrinsic facet containing it whenever
possible. Otherwise it has exactly one containing facet by the
edge certificates. Two groups assigned to this second kind of facet
have a common mean and hence coincide by maximality.
-/
namespace Zakharov.Transport
open Finset Last Ten Face Small
open scoped Classical
variable {m p : ℕ} {P : Configuration (Fin m) 3}

namespace Plane

private def Assigned (P : Configuration (Fin m) 3) (S : Finset (Fin m)) (d : I) :=
  S ⊆ wall P d ∧ (Intrinsic P (wall P d) ∨ ∀ j, S ⊆ wall P j → j = d)

private theorem assign (lo : 42 < m) (large : 2 * L 4 < m)
    (hg : Flats (fun j i => P i j)) (mem : ∀ i, P i ∈ model7)
    {S : Finset (Fin m)} (hs : MaxGroup P S) : ∃ d, Assigned P S d := by
  obtain ⟨d,hd⟩ := hs.2.1.wall mem
  by_cases h : ∃ c, S ⊆ wall P c ∧ c ≠ d
  · obtain ⟨c,hc,ne⟩ := h
    obtain ⟨i,_,_⟩ := hs.1.exists_pair_ne
    rcases pair_intrinsic lo large hg mem ne
        ⟨i.val,(mem_filter.mp (hc i.property)).2,(mem_filter.mp (hd i.property)).2⟩ with a|b
    · exact ⟨c,hc,.inl a⟩
    · exact ⟨d,hd,.inl b⟩
  · exact ⟨d,hd,.inr (fun c hc => not_ne_iff.mp (fun ne => h ⟨c,hc,ne⟩))⟩

private theorem Assigned.unique {S T : Finset (Fin m)} {d : I}
    (hs : Assigned P S d) (ht : Assigned P T d)
    (hS : MaxGroup P S) (hT : MaxGroup P T) (mem : ∀ i, P i ∈ model7) : S = T := by
  by_cases full : Intrinsic P (wall P d)
  · exact (hS.2.2 _ full hs.1).symm.trans (hT.2.2 _ full ht.1)
  · exact hS.common_wall hT mem hs.1 ht.1 (hs.2.resolve_left full) (ht.2.resolve_left full)

/-- A purely geometric bound on the number of maximal intrinsic groups. -/
theorem assign_groups (lo : 42 < m) (large : 2 * L 4 < m)
    (hg : Flats (fun j i => P i j)) (mem : ∀ i, P i ∈ model7)
    (A : Finset (Finset (Fin m))) (group : ∀ S ∈ A, MaxGroup P S) :
    ∃ f : A → I, Function.Injective f ∧ ∀ S, S.val ⊆ wall P (f S) := by
  choose f h using fun S : A => assign lo large hg mem (group S.val S.property)
  refine ⟨f,fun S T eq => Subtype.ext ?_,fun S => (h S).1⟩
  exact (h S).unique (eq.symm ▸ h T) (group _ S.property) (group _ T.property) mem

end Plane

variable {K : Type} [Field K] [Finite K] [Fact p.Prime] [Algebra (ZMod p) K]
    {X : Fin m → Fin 2 → K}

theorem model_seven_forced (hp : 2^1048576 < p)
    (lo : 42 < m) (large : 2 * L 4 < m) (hi : m ≤ 126) (gap : weak p 5 < m)
    (hx : Readout p (Plane.point (reduce p P) X)) (hg : Flats (fun j i => P i j))
    (mem : ∀ i, P i ∈ model7) (d : I) :
    ∃ T ⊆ univ.filter (fun i => bary (P i) d = 0),
      ∃ v, v ≠ 0 ∧ Plane.Forced (reduce p P) X T v := by
  have cert : model7.all (fun a => decide (∀ j, (a j).natAbs ≤ 4)) := by decide +kernel
  have small (i j) : (P i j).natAbs ≤ 2^2685 :=
    ((of_decide_eq_true (List.all_eq_true.mp cert _ (mem i))) j).trans (by decide +kernel)
  obtain ⟨A,sub,card,forced⟩ := Plane.four_groups hp hi P small hx gap
  obtain ⟨f,inj,inc⟩ := Plane.assign_groups lo large hg mem A (fun S hs =>
    ((Plane.positiveGroups_mem P S).mp (sub hs)).1)
  have onto := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,card]; rfl⟩
  obtain ⟨T,rfl⟩ := onto.2 d
  exact ⟨T.val,inc T,forced _ T.property⟩

assert_kernel_only Plane.assign_groups
assert_kernel_only model_seven_forced
#print axioms Zakharov.Transport.model_seven_forced
end Zakharov.Transport
