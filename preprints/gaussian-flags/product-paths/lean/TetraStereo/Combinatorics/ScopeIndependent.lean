import TetraStereo.Combinatorics.ScopeFactor
import TetraStereo.Combinatorics.ScopeLanes

/-! # Exact independence in the global table and its represented completion -/
namespace Graviterra.Scope
open Passage RankForcing RankForcing.Table GridMetric LossGrid Radix
noncomputable section
variable {ι : Type} [DecidableEq ι] {S : SignedSelection.Rules} (h : SignedSelection.Output S)
    (c : Clock) (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
local notation "D" => model h c A
local notation "G" => realized (Charts.globalTable (model h c A))
variable {s t : Finset ι} {m n : ℕ}

theorem independent_diagrams {J K : Type}
    (x : J → Name A) (y : K → Name A) (d : Disjoint s t)
    (hx : ∀ i, (x i).support ⊆ s) (hy : ∀ j, (y j).support ⊆ t)
    (a : Term (J × ℝ) m) (b : Term (K × ℝ) n) :
    (D).globalTable.r (BlockProgram.matrix (a.reindex (Prod.map x id)) (b.reindex (Prod.map y id))) =
      (D).globalTable.r (a.reindex (Prod.map x id)) *
        (D).globalTable.r (b.reindex (Prod.map y id)) :=
  (D).factor x y (s := s ∪ t)
    (fun i => (hx i).trans Finset.subset_union_left)
    (fun j => (hy j).trans Finset.subset_union_right) _ _
    (lane_tests h c A d x y hx hy).columns
    (fun i => in_lane h c ((x i).valid s) 0) (fun j => in_lane h c ((y j).valid t) 1) a b

variable {A}
def used (a : Term (Name A × ℝ) m) := footprint (fun i => i.1.support) a

omit [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] in
theorem express (a : Term (Name A × ℝ) m) (sub : used a ⊆ s) :
    ∃ b : Term ({x : Name A // x.support ⊆ s} × ℝ) m,
      b.reindex (Prod.map Subtype.val id) = a := by
  obtain ⟨v,e⟩ := localize (fun i => i.1.support) a sub
  refine ⟨v.reindex (fun z => (⟨z.val.1,z.property⟩,z.val.2)),?_⟩
  rw [reindex_twice]
  exact e

variable (A)
theorem independent (a : Term (Name A × ℝ) m) (b : Term (Name A × ℝ) n)
    (d : Disjoint (used a) (used b)) :
    (D).globalTable.r (BlockProgram.matrix a b) =
      (D).globalTable.r a * (D).globalTable.r b := by
  obtain ⟨p,e⟩ := express a (Finset.Subset.refl _)
  obtain ⟨q,f⟩ := express b (Finset.Subset.refl _)
  have v := independent_diagrams h c A Subtype.val Subtype.val d
    (fun i => i.property) (fun j => j.property) p q
  rw [e,f] at v
  exact v

section
variable {Λ : Type} (R : Term.Rules Λ Term.Valid)
local notation "T" => Term.universal R

private theorem pass_limits (a : (T).Seq m) (b : (T).Seq n)
    (d : ∀ k, R.r (BlockProgram.matrix (a.val k) (b.val k)) = R.r (a.val k) * R.r (b.val k)) :
    let r := (T).seqTable.representation
    let B := boxSpace (r.rel a) (r.rel b)
    r.rel ((T).seqTable.box a b) = B ∧
      ∀ v : (T).Seq (m*n), r.rel v = B →
        (T).seqTable.r v = (T).seqTable.r a * (T).seqTable.r b := by
  apply (T).representedBox
  intro k
  rw [← BlockProgram.matrix_eq]
  exact d k
end

local notation "T" => Term.universal (Charts.globalTable (model h c A))

theorem independent_limits (a : (T).Seq m) (b : (T).Seq n)
    (d : ∀ k, Disjoint (used (a.val k)) (used (b.val k))) :
    let r := (T).seqTable.representation
    let B := boxSpace (r.rel a) (r.rel b)
    r.rel ((T).seqTable.box a b) = B ∧
      ∀ v : (T).Seq (m*n), r.rel v = B →
        (T).seqTable.r v = (T).seqTable.r a * (T).seqTable.r b := by
  exact pass_limits (D).globalTable a b fun k => independent h c A (a.val k) (b.val k) (d k)

#print axioms independent_diagrams
#print axioms express
#print axioms independent
#print axioms independent_limits
end
end Graviterra.Scope
