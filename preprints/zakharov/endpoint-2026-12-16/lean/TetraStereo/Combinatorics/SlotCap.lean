import TetraStereo.Combinatorics.SlotCapPrime
import TetraStereo.Combinatorics.InteriorProject

/-! # At most 34 labels in a four-dimensional unit configuration

Normalize over the full lattice of integral rows. A rank of at most
three forces a tighter bound. In rank four there are at most sixteen
maximal supports, so a large configuration admits a nontrivial support
and the single-marker bound applies.
-/
namespace Zakharov.Lattice

open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical

variable {n : ℕ}

theorem SlotCap.finite_cap {X : Configuration (Fin n) 4} (hu : UnitConfig X) : n ≤ 34 := by
  by_contra! many
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨f,hf⟩ := Last.family_of_integral hu
  obtain ⟨k,⟨B⟩⟩ := f.integral_base ⟨0,by omega⟩
  have h : UnitConfig (fun i j => B.b j i) := by
    intro w hw
    apply hu w
    intro j
    have g : f.Global (fun i => X i j) :=
      hf _ ⟨0,fun t => if t = j then 1 else 0,fun i => by simp⟩
    obtain ⟨c,a,ha⟩ := B.span _ g
    have gen : Generated (fun i j => B.b j i) (fun _ => True) (fun i => X i j) :=
      ⟨1,c,one_ne_zero,a,fun i _ => by rw [one_mul]; exact ha i⟩
    exact gen.agrees (fun _ => trivial) hw
  have le := B.free.dim_le B.mem
  have hk : k = 4 := by
    by_contra ne
    obtain ⟨M,hM⟩ := eventual_reduction h
    obtain ⟨p,ph,pr⟩ := Nat.exists_infinite_primes M
    letI := Fact.mk pr
    have size := cap (hM p ph pr)
    unfold Tests at size
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin,Fintype.card_fin] at size
    have small : k ≤ 3 := by omega
    interval_cases k <;> norm_num [Nat.choose] at size <;> omega
  subst k
  have cover : (univ : Finset (Fin n)) ⊆ (peaks B.b).biUnion id :=
    fun i _ => mem_biUnion.mpr (label_peak B.b i)
  have count : n ≤ 16 := calc
    _ = (univ : Finset (Fin n)).card := by simp
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ S ∈ peaks B.b, S.card := card_biUnion_le
    _ ≤ ∑ _S ∈ peaks B.b, 1 := by
      refine sum_le_sum fun S hs => le_of_not_gt fun big => ?_
      exact many.not_ge (integral_cap B.hollow h (mem_peaks.mp hs) big)
    _ = (peaks B.b).card := by simp
    _ ≤ 16 := peak_bound B.b
  omega

theorem small_cap_34 {ι : Type} [Fintype ι] {X : Configuration ι 4} (hu : UnitConfig X) :
    Fintype.card ι ≤ 34 :=
  SlotCap.finite_cap (unit_reindex hu (Fintype.equivFin ι).symm.toEmbedding)

theorem upper_four_34 : L 4 ≤ 34 := by
  obtain ⟨_,hu⟩ := lAttained 4
  exact SlotCap.finite_cap hu

theorem peak_cap_34 {b : Fin 5 → Row (Fin n)} {F : Finset (Fin n)}
    (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hf : Peak b F) :
    F.card ≤ 34 := by
  by_cases large : 1 < F.card
  · obtain ⟨q,rep⟩ := hf.1
    obtain ⟨_,h,_⟩ := interior_project ho hu (full_site hf rep large)
    simpa using small_cap_34 h
  omega

assert_kernel_only small_cap_34
assert_kernel_only upper_four_34
assert_kernel_only peak_cap_34
#print axioms Zakharov.Lattice.upper_four_34
#print axioms Zakharov.Lattice.peak_cap_34
end Zakharov.Lattice
