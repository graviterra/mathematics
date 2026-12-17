import TetraStereo.Combinatorics.UniversalMolInput
import TetraStereo.OneCenter.ProductionCIPRule1aGraphRealization

/-!
# Certified hydrogen expansion needs no final neighbour repair

The general-purpose expansion finishes by recomputing every written row
from the bond table, filtering invalid entries and deleting duplicates.
For certified input the entire pass is redundant. The induction below
tracks *all* rows, including those of fresh hydrogens, through an
arbitrary sequence of valid expansion indices. Splice order matters for
source parity, but for this invariant the splice permutation suffices.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux
open OneCenter OneCenter.RawMolecule

namespace Hydrogen

private def Adj (bs : List RawBond) (i j : ℕ) := ∃ b ∈ bs, b.connects i j = true

private theorem bounds (m : RawMolecule) (well : m.WellFormed) {i j : ℕ}
    (h : Adj m.bonds i j) : i < m.atomCount ∧ j < m.atomCount ∧ i ≠ j := by
  obtain ⟨b,hb,c⟩ := h
  obtain ⟨l,r,d⟩ := well b hb
  simp [RawBond.connects] at c
  rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨l,r,d⟩
  · exact ⟨r,l,d.symm⟩

private theorem adj_iff (m : RawMolecule) (well : m.WellFormed) (i j : ℕ) :
    Adj m.bonds i j ↔ 0 < m.bondOrder i j := by
  by_cases h : i = j
  · subst j
    rw [m.bondOrder_self]
    exact iff_of_false (fun a => (bounds m well a).2.2 rfl) (lt_irrefl _)
  exact (m.bondOrder_pos_iff_exists_bond h).symm

private def RowsExact (s : HydrogenExpansionState) :=
  ∀ i, i < s.1.length → (s.2.2.getD i []).Nodup ∧
    ∀ j, j ∈ s.2.2.getD i [] ↔ Adj s.2.1 i j

private theorem written (s : HydrogenExpansionState) (full : s.2.2.length = s.1.length)
    (i : ℕ) (hi : i < s.1.length) :
    s.toRawMolecule.writtenNeighbors i = s.2.2.getD i [] := by
  have lt := show i < s.2.2.length by omega
  simp [writtenNeighbors, HydrogenExpansionState.toRawMolecule,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]

private theorem rows_iff (s : HydrogenExpansionState) (full : s.2.2.length = s.1.length)
    (well : s.toRawMolecule.WellFormed) :
    RowsExact s ↔ s.toRawMolecule.WrittenNeighborExact := by
  constructor
  · intro h
    apply WrittenNeighborExact.of_at
    intro i
    rw [written s full i i.isLt]
    exact ⟨(h i i.isLt).1, fun j hj => (bounds s.toRawMolecule well
      (((h i i.isLt).2 j).mp hj)).2.1, fun j =>
        ((h i i.isLt).2 j).trans (adj_iff s.toRawMolecule well i j)⟩
  · intro h i hi
    have a := WrittenNeighborExact.at _ h ⟨i,hi⟩
    simp only [written s full i hi] at a
    refine ⟨a.1, fun j => ?_⟩
    by_cases hj : j < s.1.length
    · exact (a.2.2 ⟨j,hj⟩).trans (adj_iff s.toRawMolecule well i j).symm
    exact iff_of_false (fun b => hj (a.2.1 j b))
      (fun b => hj (bounds s.toRawMolecule well b).2.1)

private def bonds (idx : ℕ) (ids : List ℕ) : List RawBond :=
  ids.map fun j => ⟨idx,j,.single⟩

private theorem spliced (bs : List RawBond) (pred : Option (Option ℕ))
    (idx : ℕ) (ids : List ℕ) (i j : ℕ) :
    Adj (spliceHydrogenBondsWithPredecessor pred bs idx (bonds idx ids)) i j ↔
      Adj bs i j ∨ (idx = i ∧ j ∈ ids) ∨ (idx = j ∧ i ∈ ids) := by
  have p := spliceHydrogenBondsWithPredecessor_perm pred bs idx (bonds idx ids)
  unfold Adj
  simp only [p.mem_iff, List.mem_append]
  simp only [bonds, List.mem_map]
  constructor
  · rintro ⟨b,h,c⟩
    rcases h with hb | ⟨k,hk,rfl⟩
    · exact Or.inl ⟨_,hb,c⟩
    simp [RawBond.connects] at c
    rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,hk⟩)
    · exact .inr (.inr ⟨rfl,hk⟩)
  · rintro (⟨b,h,c⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact ⟨b,.inl h,c⟩
    · exact ⟨_,.inr ⟨_,h,rfl⟩, by simp [RawBond.connects]⟩
    · exact ⟨_,.inr ⟨_,h,rfl⟩, by simp [RawBond.connects]⟩

private theorem fresh (n k i : ℕ) :
    i ∈ (List.range k).map (n + ·) ↔ n ≤ i ∧ i < n + k := by
  refine ⟨freshHydrogenId_bounds n k i, fun h => ?_⟩
  exact List.mem_map.mpr ⟨i-n,List.mem_range.mpr (by omega),by omega⟩

private theorem rows_step (s : HydrogenExpansionState) (idx k : ℕ) (pred : Option (Option ℕ))
    (prev : Bool) (hi : idx < s.1.length) (full : s.2.2.length = s.1.length)
    (well : s.toRawMolecule.WellFormed) (h : RowsExact s) :
    let ids := (List.range k).map (s.1.length + ·)
    let updated := s.2.2.set idx (insertHydrogenInOrder (s.2.2.getD idx []) prev ids)
    RowsExact (s.1 ++ List.replicate k (AtomSpec.aliphatic Element.H),
      spliceHydrogenBondsWithPredecessor pred s.2.1 idx (bonds idx ids),
      updated ++ ids.map (fun _ => [idx])) := by
  intro ids updated i lt
  have llen : updated.length = s.1.length := by simp [updated,full]
  simp only [List.length_append, List.length_replicate] at lt
  simp only [spliced]
  by_cases old : i < s.1.length
  · have outside : i ∉ ids := fun a => (Nat.not_le.mpr old) (freshHydrogenId_bounds _ _ _ a).1
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega)]
    by_cases isCenter : idx = i
    · subst i
      rw [show updated[idx]? = some (insertHydrogenInOrder (s.2.2.getD idx []) prev ids) from
        List.getElem?_set_self (by omega)]
      have p := insertHydrogenInOrder_perm (s.2.2.getD idx []) prev ids
      simp only [Option.getD_some, p.nodup_iff, List.nodup_append, p.mem_iff, List.mem_append]
      refine ⟨⟨freshHydrogenIds_nodup _ _, (h idx hi).1, ?_⟩, ?_⟩
      · intro a ha b hb eq
        subst b
        exact (Nat.not_le.mpr (show a < s.1.length from
          (bounds s.toRawMolecule well (((h idx hi).2 a).mp hb)).2.1))
          (freshHydrogenId_bounds _ _ _ ha).1
      · intro j
        rw [(h idx hi).2 j]
        simp [outside,or_comm]
    · rw [show updated[i]? = s.2.2[i]? from List.getElem?_set_ne isCenter,
        ← List.getD_eq_getElem?_getD]
      exact ⟨(h i old).1, fun j => by rw [(h i old).2 j]; simp [isCenter,outside]⟩
  · have member : i ∈ ids := (fresh _ _ _).mpr ⟨by omega,lt⟩
    have pos : i - updated.length < ids.length := by simp [ids,llen]; omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      List.getElem?_map,List.getElem?_eq_getElem pos]
    refine ⟨by simp, fun j => ?_⟩
    have empty : ¬ Adj s.2.1 i j := fun a => old (bounds s.toRawMolecule well a).1
    simp [empty,show idx ≠ i by omega,member,eq_comm]

private theorem rows_fold (m : RawMolecule) (indices : List ℕ) (s : HydrogenExpansionState)
    (ok : ∀ i ∈ indices, i < m.atomCount) (full : s.ShapeInvariant m)
    (well : s.toRawMolecule.WellFormed) (h : RowsExact s) :
    RowsExact (indices.foldl (withExplicitHydrogensStep m) s) := by
  induction indices generalizing s with
  | nil => exact h
  | cons i is ih =>
    have hi := ok i (by simp)
    refine ih _ (fun j hj => ok j (List.mem_cons_of_mem i hj))
      (withExplicitHydrogensStep_preserves_shapeInvariant m s i full)
      (withExplicitHydrogensStep_preserves_wellFormed m s i full hi well) ?_
    simp only [withExplicitHydrogensStep]
    split
    · exact h
    exact rows_step s i _ _ _ (lt_of_lt_of_le hi full.originalAtoms) full.fullOrder well h

/-- No uniqueness of the step indices is needed for row correctness.
Repeating an index creates another block with new identifiers. -/
theorem no_repair (m : RawMolecule) (admitted : m.StereochemicalAdmissible)
    (indices : List ℕ) (ok : ∀ i ∈ indices, i < m.atomCount) :
    let s := indices.foldl (withExplicitHydrogensStep m) (initialHydrogenExpansionState m)
    s.toRawMolecule.withExactWrittenNeighbors = s.toRawMolecule := by
  intro s
  have init := initialHydrogenExpansionState_stereochemicalAdmissible m admitted
  have shape := initialHydrogenExpansionState_shapeInvariant m
  have full : s.2.2.length = s.1.length :=
    (fold_withExplicitHydrogensStep_preserves_shapeInvariant m indices _ shape).fullOrder
  have well : s.toRawMolecule.WellFormed :=
    (fold_withExplicitHydrogensStep_preserves_admissible m indices _ ok shape init.1).1
  have ex := (rows_iff s full well).mp (rows_fold m indices _ ok shape init.1.1
    ((rows_iff _ shape.fullOrder init.1.1).mpr init.2))
  have eq : (List.range s.toRawMolecule.atomCount).map s.toRawMolecule.exactWrittenNeighbors =
      s.2.2 := by
    apply List.ext_getElem
    · simp [atomCount,HydrogenExpansionState.toRawMolecule,full]
    · intro i _ hi
      have lt : i < s.1.length := by omega
      rw [List.getElem_map,List.getElem_range]
      exact (exactWrittenNeighbors_eq_of_exact _ ex ⟨i,lt⟩).trans
        ((written s full i lt).trans (by simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi]))
  unfold withExactWrittenNeighbors
  rw [eq]
  rfl

assert_kernel_only no_repair

end Hydrogen

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux
