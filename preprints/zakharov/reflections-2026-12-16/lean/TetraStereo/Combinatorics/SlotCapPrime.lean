import TetraStereo.Combinatorics.SlotCapGeometry
import TetraStereo.Combinatorics.CubicSpan

/-! # Excluding 35 vertices by a single marked support

With 35 old labels and one fresh marker there is a cubic relation.
Its old support must span all four dimensions. But localization forces
that same support into the proper flat carrying the marker.
-/
namespace Zakharov.Lattice.SlotCap

open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 4 → Row (Fin n)} {S : Finset (Fin n)} {q : Fin 4 → ℤ}

theorem collision [Fact p.Prime] (v : Option (Fin n) → Space p 4) (hn : 35 ≤ n) :
    ∃ w : Option (Fin n) → ZMod p, Kills v w 4 ∧ w ≠ 0 := by
  let F (w : Option (Fin n) → ZMod p) (l : Tests 4) := ∑ i, w i * evalTest l (v i)
  have ct : Fintype.card (Tests 4) = 35 := by
    unfold Tests
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    decide
  obtain ⟨u,t,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,ZMod.card,ct]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega))
  refine ⟨u-t,?_,sub_ne_zero.mpr ne⟩
  intro l hl
  have eq := congrFun he (padded l (show l.length < 4 by omega))
  simp only [F,eval_padded] at eq
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,eq,sub_self]

theorem marked_cap [Fact p.Prime] (ho : HollowImage b) (peak : Peak b S)
    (rep : Represents b S q) (hv : Hollow p (reduce p (fun i j => b j i)))
    (dis : ∀ i, reduce p (fun i j => b j i) i ≠ (fun j => (q j : ZMod p))) :
    n ≤ 34 := by
  by_contra! big
  letI : NeZero n := ⟨by omega⟩
  let v := reduce p (fun i j => b j i)
  let x := fun j => (q j : ZMod p)
  obtain ⟨u,⟨k,nz⟩,zero⟩ := normal (p:=p) ho rep
  let a (l : Option (Fin 4)) := l.elim (-(∑ j, u j * (q j : ZMod p))) u
  have ne : a ≠ 0 := fun e => nz (congrFun e (some k))
  have van (i) (hi : i ∈ S) : layer_read a (v i) = 0 := by
    simp [layer_read,a,v,reduce,zero i hi]
  have small : S.card ≤ 11 := layer_cap hv S ne van
  have many : 20 < Fintype.card ↥(Sᶜ) := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin]
    omega
  let f : ↥(Sᶜ) ↪ Option (Fin n) := ⟨fun i => some i.val,
    fun _ _ e => Subtype.ext (Option.some.inj e)⟩
  have safe (i) : Safe4 (extend v x) (f i) :=
    outside peak rep hv (mem_compl.mp i.property)
  obtain ⟨w,kill,nw⟩ := collision (extend v x) big
  apply ne
  refine cubic_marked_span kill hv dis nw a fun i hi => van i ?_
  exact by_contra fun out => hi (localize4 kill f safe many (outside peak rep hv out))

theorem integral_cap (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (peak : Peak b S) (hs : 1 < S.card) : n ≤ 34 := by
  obtain ⟨q,rep⟩ := peak.1
  choose j hj using fun i => Function.ne_iff.mp (fresh hu peak rep hs i)
  let D (i) := b (j i) i - q (j i)
  obtain ⟨M,hM⟩ := eventual_reduction hu
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (M + (∑ i, (D i).natAbs) + 1)
  letI := Fact.mk pr
  apply marked_cap ho peak rep (hM p (by omega) pr)
  intro i eq
  have div : (p : ℤ) ∣ D i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold D
    rw [Int.cast_sub,sub_eq_zero]
    exact congrFun eq (j i)
  have le := Int.natAbs_le_of_dvd_ne_zero div (sub_ne_zero.mpr (hj i))
  rw [Int.natAbs_natCast] at le
  have ge := single_le_sum (f:=fun a => (D a).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have lt : p ≤ ∑ i, (D i).natAbs := le.trans ge
  omega

assert_kernel_only marked_cap
assert_kernel_only integral_cap
#print axioms Zakharov.Lattice.SlotCap.integral_cap
end Zakharov.Lattice.SlotCap
