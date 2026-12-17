import TetraStereo.Combinatorics.LatticeInsert

/-! # An upper bound of 125 in dimension five

With 126 vertices a 127th label forces a relation on quartic moments.
An integral site on a maximal support would force that relation to
vanish both off and on the support.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {p n : ℕ} {b : Fin 5 → Row (Fin n)} {S : Finset (Fin n)} {z : Fin 5 → ℤ}

theorem choose_prime (h : UnitConfig (fun i j => b j i)) (rep : Represents b S z)
    (hs : 2 < S.card) :
    ∃ p : ℕ, p.Prime ∧ Hollow p (reduce p (fun i j => b j i)) ∧
      ∀ i : ↥S, reduce p (fun i j => b j i) i.val ≠ (fun j => (z j : ZMod p)) := by
  choose j hj using fun i => Function.ne_iff.mp (fresh h rep hs i)
  let D (i : ↥S) := b (j i) i.val - z (j i)
  obtain ⟨M,hM⟩ := eventual_reduction h
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max M ((∑ i, (D i).natAbs) + 1))
  refine ⟨p,pr,hM p ((le_max_left _ _).trans hp) pr,fun i eq => ?_⟩
  have div : (p : ℤ) ∣ D i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold D
    rw [Int.cast_sub,sub_eq_zero]
    exact congrFun eq (j i)
  have le := Int.natAbs_le_of_dvd_ne_zero div (sub_ne_zero.mpr (hj i))
  rw [Int.natAbs_natCast] at le
  have ge := single_le_sum (f:=fun a => (D a).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (not_lt_of_ge (le.trans ge)) ((le_max_right _ _).trans hp)

theorem exclude_large [NeZero n] [Fact p.Prime] (ho : HollowImage b)
    (peak : Peak b S) (rep : Represents b S z) (large : 2 < S.card)
    (hv : Hollow p (reduce p (fun i j => b j i)))
    (ne : ∀ i : ↥S, reduce p (fun i j => b j i) i.val ≠ (fun j => (z j : ZMod p))) :
    n ≤ 125 := by
  by_contra! many
  let v := reduce p (fun i j => b j i)
  let q : Space p 5 := fun j => (z j : ZMod p)
  obtain ⟨r,hr⟩ := project ho rep hv
  have small : S.card ≤ 36 := by
    simpa using small_cap hr le_rfl
  have count : 42 < Sᶜ.card := by
    rw [card_compl,Fintype.card_fin]; omega
  let f : Fin Sᶜ.card → Option (Fin n) := fun a => some (Sᶜ.equivFin.symm a).val
  have inj : Function.Injective f := fun _ _ e =>
    Sᶜ.equivFin.symm.injective (Subtype.ext (Option.some.inj e))
  have safe (a) : Safe (extend v q) (f a) :=
    outside peak rep hv (mem_compl.mp (Sᶜ.equivFin.symm a).property)
  obtain ⟨w,hw,nz⟩ := collision (extend v q) many
  have hz (i) (hi : i ∉ S) : w (some i) = 0 :=
    localize hw f inj safe count (outside peak rep hv hi)
  have inside (i : ↥S) : w (some i.val) = 0 := by
    have sub : Hollow p (fun i : ↥S => v i.val) := by
      intro t ht a c
      exact Subtype.ext (hv (fun j => (t j).val) ht a c)
    exact flat_elimination sub ne (by simpa using large) r hr
      (w:=fun x => w (some x.val)) (cut hw hz r) i
  have old (i) : w (some i) = 0 := by
    by_cases hi : i ∈ S
    · exact inside ⟨i,hi⟩
    · exact hz i hi
  apply nz
  funext a
  cases a with
  | some i => exact old i
  | none => simpa [Fintype.sum_option,mon,old] using hw [] (by simp)

theorem upper : L 5 ≤ 125 := by
  by_cases small : L 5 ≤ 64
  · omega
  letI : NeZero (L 5) := ⟨by omega⟩
  obtain ⟨X,h⟩ := lAttained 5
  obtain ⟨b,ho,hu⟩ := normalize h (by omega)
  obtain ⟨S,peak,large⟩ := large_peak b (by omega)
  obtain ⟨z,rep⟩ := peak.1
  obtain ⟨p,pr,hv,ne⟩ := choose_prime hu rep large
  letI := Fact.mk pr
  exact exclude_large ho peak rep large hv ne

theorem interval : 42 ≤ L 5 ∧ L 5 ≤ 125 := ⟨edel,upper⟩

assert_kernel_only exclude_large
assert_kernel_only upper
assert_kernel_only interval
#print axioms Zakharov.Lattice.interval
end Zakharov.Lattice
