import TetraStereo.Combinatorics.SilentKernel
import TetraStereo.Combinatorics.SlotNormal

/-! # Extracting a quadratic relation with at most four old vertices -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module

theorem silent_flat (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hq : Site b F q) {w : Fin n → ℚ} {U : Quartic5}
    (off : ∀ i, i ∉ F → w i = 0)
    (lift : U = rationalColumn q + ∑ i, w i • vertexColumn b i)
    (big : 3 ≤ finrank ℚ (LinearMap.ker (contract U))) :
    (univ.filter (fun i => w i ≠ 0)).card ≤ 4 := by
  let J := univ.filter (fun i => w i ≠ 0)
  have le : LinearMap.ker (contract U) ≤ LinearMap.ker (flatRead (flatCloud b J)) := by
    intro a ha
    apply LinearMap.mem_ker.mpr
    funext i
    have nz := (mem_filter.mp i.property).2
    have fi : i.val ∈ F := by_contra fun bad => nz (off i.val bad)
    have zero : w i.val * valueAt (fun j => b j i.val) a = 0 :=
      individual ho hu hq off lift big a (LinearMap.mem_ker.mp ha) (some ⟨i.val,fi⟩)
    exact (mul_eq_zero.mp zero).resolve_left nz
  have sz := flat_cap (d:=2) (flatCloud b J)
    (unit_reindex hu (Function.Embedding.subtype (· ∈ J)))
    (by have := big.trans (Submodule.finrank_mono le);omega)
  rw [Fintype.card_coe] at sz
  refine sz.trans ?_
  unfold Tests
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
  decide

theorem silent_relation (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (rules : NormalRules b f)
    (pos : ∀ F ∈ nontrivialPeaks b, ∀ i, 0 ≤ valueAt (fun l => b l i) (f F))
    (ht : PrivateLift b T) (rank : 5 ≤ normalRank f (nontrivialPeaks b)) :
    ∃ F q, ∃ (w : Fin n → ℚ) (a : ℚ), Site b F q ∧ a ≠ 0 ∧
      (univ.filter (fun i => w i ≠ 0)).card ≤ 4 ∧
      a • squareAt q + ∑ i, w i • squareAt (fun j => b j i) = 0 := by
  obtain ⟨F,_,q,hq,big⟩ := silent_kernel ho hu hn rules ht rank
  obtain ⟨G,hg,gf⟩ := exists_mem_ne (lt_of_lt_of_le (by decide : 1 < 5)
    (silent_floor ho hu hn rules ht)) F
  obtain ⟨gm,silent⟩ := mem_filter.mp hg
  have gq := hq.value_pos (mem_nontrivialPeaks.mp gm).1 gf
    (fun i hi => (rules.van G gm i).mpr hi)
    (fun i hi => (pos G gm i).lt_of_ne (Ne.symm (mt (rules.van G gm i).mp hi)))
  obtain ⟨w,off,lift⟩ := ht hq
  have small := silent_flat ho hu hq off lift big
  let a := valueAt q (f G)
  let r (i) := valueAt (fun j => b j i) (f G)
  refine ⟨F,q,fun i => w i * (r i * r i),a*a,hq,mul_ne_zero gq.ne' gq.ne',?_,?_⟩
  · refine (card_le_card ?_).trans small
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(left_ne_zero_of_mul (mem_filter.mp hi).2)⟩
  have z : lowerCubic (f G) (lowerSlot (f G) (T (quarticClass b q))) = 0 :=
    silent G gm _
  rw [lift] at z
  simpa only [map_add,map_sum,map_smul,vertexColumn,lower_column,lower_cubicAt,smul_smul,
    mul_assoc,a,r] using z

assert_kernel_only silent_flat
assert_kernel_only silent_relation
#print axioms Zakharov.Lattice.silent_relation
end Zakharov.Lattice
