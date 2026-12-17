import TetraStereo.Combinatorics.TernaryCredit

/-! # Hall's condition without a diagonal condition -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}
variable {p : ι → ι} {i j : ι} {S : Finset ι}

def SmallBases (v : ι → Pt) (good : Pt → Prop) (pat : Pt → Finset α) : Prop :=
  ∀ C, Bottom good pat C → (labels v pat C).card ≤ 4

theorem hall_bound (hp : Rooted v p) (inj : Function.Injective v)
    (gv : ∀ i, good (v i)) (hu : UnitConfig v) (cl : Steps v good pat)
    (cap : SmallBases v good pat) (s : ∀ i ∈ S, p i ≠ i) :
    S.card ≤ (S.biUnion (menu v good pat p)).card := by
  let K := S.biUnion (menu v good pat p)
  let block (C) := bank good pat C ∩ K
  let B := bases good pat
  have dis : (B : Set (Finset α)).PairwiseDisjoint block := by
    intro A _ D _ ne
    exact disjoint_left.mpr fun _ x y =>
      ne (bank_unique (mem_inter.mp x).1 (mem_inter.mp y).1)
  have sub : B.biUnion block ⊆ K := by
    intro r m
    obtain ⟨_,_,a⟩ := mem_biUnion.mp m
    exact (mem_inter.mp a).2
  have bound : 2 * S.card ≤ 2 * K.card := calc
    _ = ∑ _i ∈ S, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ S, ∑ C ∈ B, credit v good pat p i C :=
      sum_le_sum fun i si => child_credit hp inj gv (s i si)
    _ = ∑ C ∈ B, ∑ i ∈ S, credit v good pat p i C := sum_comm
    _ ≤ ∑ C ∈ B, 2 * (block C).card := by
      apply sum_le_sum
      intro C mc
      have hc : Bottom good pat C := (mem_filter.mp mc).2
      exact bank_credit hp inj gv hu cl hc (cap C hc) S
    _ = 2 * (B.biUnion block).card := by rw [card_biUnion dis,mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card sub)
  exact Nat.le_of_mul_le_mul_left bound (by decide)

theorem child_match (hp : Rooted v p) (inj : Function.Injective v)
    (gv : ∀ i, good (v i)) (hu : UnitConfig v) (cl : Steps v good pat)
    (cap : SmallBases v good pat) :
    ∃ f : {i // p i ≠ i} → Res, Function.Injective f ∧ ∀ i, f i ∈ menu v good pat p i.val := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun i : {i // p i ≠ i} => menu v good pat p i.val)).mp
  intro A
  let t : {i // p i ≠ i} → ι := Subtype.val
  have b := hall_bound (S:=A.image t) hp inj gv hu cl cap (by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property)
  rw [card_image_of_injective _ (show Function.Injective t from Subtype.val_injective)] at b
  refine b.trans (card_le_card ?_)
  intro r m
  obtain ⟨i,hi,ri⟩ := mem_biUnion.mp m
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_biUnion.mpr ⟨j,hj,ri⟩

assert_kernel_only hall_bound
assert_kernel_only child_match
#print axioms Zakharov.Lattice.Ternary.hall_bound
end Zakharov.Lattice.Ternary
