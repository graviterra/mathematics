import TetraStereo.Combinatorics.TernarySupply

/-! # The off-line witness is automatic for a unit configuration -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}

theorem unit_apart (hu : UnitConfig v) (big : 2 < (labels v pat C).card) : Apart v pat C := by
  intro x y ne
  obtain ⟨j,nj⟩ : ∃ j, x j ≠ y j := Function.ne_iff.mp ne
  let d (k : Fin 5) := x k - y k
  let f (k : Fin 5) (z : Pt) := d j * (z k - y k) - d k * (z j - y j)
  have sl (k) : Slice (f k) := by
    intro a b c h
    unfold f
    linear_combination d j * h k - d k * h j
  have fx (k) : f k x = 0 := by unfold f d;ring
  have fy (k) : f k y = 0 := by simp [f]
  by_contra fail
  have van (k) (i : ↥(labels v pat C)) : f k (v i.val) = 0 :=
    by_contra fun h => fail ⟨_,sl k,fx k,fy k,i.val,i.property,h⟩
  let Y : Configuration ↥(labels v pat C) 1 := fun i _ => v i.val j
  have gen (k) : Generated Y (fun _ => True) (fun i => v i.val k) := by
    refine ⟨d j,d j * y k - d k * y j,sub_ne_zero.mpr nj,fun _ => d k,fun i _ => ?_⟩
    have eq := van k i
    unfold f at eq
    simp [Y]
    linear_combination eq
  have u : UnitConfig Y := by
    intro w hw
    apply unit_reindex hu (Function.Embedding.subtype (· ∈ labels v pat C)) w
    exact fun k => (gen k).agrees (fun _ => trivial) hw
  obtain ⟨M,hM⟩ := finite_eventual_reduction u
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes M
  letI := Fact.mk pr
  have bd := cap (hM p hp pr)
  rw [Fintype.card_coe] at bd
  have ct : Fintype.card (Tests 1) = 1 := by
    unfold Tests
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    decide
  omega

assert_kernel_only unit_apart
end Zakharov.Lattice.Ternary
