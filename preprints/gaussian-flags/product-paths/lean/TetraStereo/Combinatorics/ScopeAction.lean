import TetraStereo.Combinatorics.ScopeFlags
import TetraStereo.Combinatorics.MoveRank

/-! # From finite chart symmetries to a global rank action

Witnesses for different finite families can live in unrelated charts.
To compose two such witnesses, move both comparisons to the union of
their supports. No coherent choice of chart transformations is needed.
-/
namespace Graviterra.Scope
open Passage RankForcing
noncomputable section
variable {ι κ : Type} [DecidableEq ι] {S : SignedSelection.Rules}
  {h : SignedSelection.Output S} {n : ℕ}

/-- A term uses only finitely many names, with all levels retained. -/
theorem finite_names (a : Term (κ × ℝ) n) :
    ∃ (J : Type) (_ : Finite J) (f : J → κ) (b : Term (J × ℝ) n),
      b.reindex (Prod.map f id) = a := by
  classical
  let d := fun x : κ × ℝ => ({x} : Finset (κ × ℝ))
  let t := footprint d a
  let J := {x // d x ⊆ t}
  have fin : Finite J := Finite.of_injective
    (fun x : J => (⟨x.val,Finset.singleton_subset_iff.mp x.property⟩ : ↥t))
    (fun _ _ e => Subtype.ext (congrArg (fun z : ↥t => z.val) e))
  obtain ⟨b,z⟩ := localize d (s := t) a (Finset.Subset.refl _)
  refine ⟨J,fin,fun j => j.val.1,b.reindex (fun j : J => (j,j.val.2)),?_⟩
  rw [reindex_twice]
  exact z

theorem rename_family {J : Type} (g : Equiv.Perm κ) (f : J → κ) (b : Term (J × ℝ) n) :
    Term.rename (Series.withLevels g ℝ) (b.reindex (Prod.map f id)) =
      b.reindex (Prod.map (g ∘ f) id) := by
  induction b <;> simp only [Term.rename,Term.reindex, *]
  rfl

namespace Charts
variable (D : Charts h ι κ)

/-- Simultaneous rank equality in some common chart for each finite list. -/
def LocalRanks (g : Equiv.Perm κ) : Prop :=
  ∀ {J : Type} [Finite J] (f : J → κ), ∃ s : Finset ι,
    (∀ j, D.dom (f j) ⊆ s) ∧ (∀ j, D.dom (g (f j)) ⊆ s) ∧
      Sample.SameRanks (fun j => D.eval s (f j)) (fun j => D.eval s (g (f j)))

theorem rank_move (g : Equiv.Perm κ) (a : D.LocalRanks g) :
    Series.withLevels g ℝ ∈ Term.rankPermutations D.globalTable := by
  intro n x
  obtain ⟨J,fin,f,b,rfl⟩ := finite_names x
  letI := fin
  obtain ⟨s,u,v,w⟩ := a f
  rw [rename_family,D.compute_family f u,D.compute_family (g ∘ f) v]
  exact (w.2 b).symm

private theorem reverse {J : Type} {f g : J → Sample h} (z : Sample.SameRanks f g) :
    Sample.SameRanks g f :=
  ⟨fun a => (z.1 a).symm,fun a => (z.2 a).symm⟩

omit [DecidableEq ι] in
private theorem enlarge {J : Type} {s t : Finset ι} (le : s ⊆ t)
    (f g : J → κ) (u : ∀ j, D.dom (f j) ⊆ s) (v : ∀ j, D.dom (g j) ⊆ s)
    (a : Sample.SameRanks (fun j => D.eval s (f j)) (fun j => D.eval s (g j))) :
    Sample.SameRanks (fun j => D.eval t (f j)) (fun j => D.eval t (g j)) :=
  (reverse (D.fit le f u)).trans (a.trans (D.fit le g v))

def motions : Subgroup (Equiv.Perm κ) where
  carrier := {g | D.LocalRanks g}
  one_mem' := by
    intro J fin f
    letI := Fintype.ofFinite J
    let s := Finset.univ.biUnion (D.dom ∘ f)
    have u (j : J) : D.dom (f j) ⊆ s :=
      Finset.subset_biUnion_of_mem (D.dom ∘ f) (Finset.mem_univ j)
    exact ⟨s,u,u,⟨fun _ => rfl,fun _ => rfl⟩⟩
  mul_mem' := by
    intro g r a b J fin f
    letI := fin
    obtain ⟨s,u,v,p⟩ := b f
    obtain ⟨t,w,z,q⟩ := a (r ∘ f)
    refine ⟨s ∪ t,fun j => (u j).trans Finset.subset_union_left,
      fun j => (z j).trans Finset.subset_union_right,?_⟩
    exact (D.enlarge Finset.subset_union_left f (r ∘ f) u v p).trans
      (D.enlarge Finset.subset_union_right (r ∘ f) (g ∘ r ∘ f) w z q)
  inv_mem' := by
    intro g a J fin f
    letI := fin
    obtain ⟨s,u,v,p⟩ := a (fun j => g.symm (f j))
    simp only [Equiv.apply_symm_apply] at v p
    exact ⟨s,v,u,reverse p⟩

def rankMove : D.motions →* Term.rankPermutations D.globalTable where
  toFun g := ⟨Series.withLevels g.val ℝ,D.rank_move g.val g.property⟩
  map_one' := Subtype.ext (Equiv.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ => rfl)

theorem rankMove_apply (g : D.motions) (x : κ) (t : ℝ) :
    (D.rankMove g).val (x,t) = (g.val x,t) := rfl

theorem rankMove_injective : Function.Injective D.rankMove := by
  intro g r e
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact congrArg (fun τ : Term.rankPermutations D.globalTable => (τ.val (x,0)).1) e

theorem move_flag (g : D.motions) (x : κ) :
    GridMetric.act (D.rankMove g) (D.flag x) = D.flag (g.val x) :=
  GridMetric.Flag.ext fun t => RankAction.onTerm (D.rankMove g) (.gen (x,t))

#print axioms finite_names
#print axioms rename_family
#print axioms rank_move
#print axioms motions
#print axioms rankMove
#print axioms rankMove_apply
#print axioms rankMove_injective
#print axioms move_flag
end Charts
end
end Graviterra.Scope
