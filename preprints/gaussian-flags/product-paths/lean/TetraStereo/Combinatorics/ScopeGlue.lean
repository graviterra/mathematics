import TetraStereo.Combinatorics.TermReindex

/-! # Exact gluing of local matrix ranks by finite support

Every finite expression has a least syntactic support. Each rank axiom
involves finitely many expressions, so it can be verified in a single
larger table. The embeddings between local geometries need not be
chosen coherently. Only ranks on the common generators must agree.
-/
namespace Graviterra.Scope
open RankForcing
noncomputable section
variable {Λ ι : Type} [DecidableEq ι] {n : ℕ}

def footprint (d : Λ → Finset ι) : ∀ {m}, Term Λ m → Finset ι
  | _, .zero _ | _, .all _ => ∅
  | _, .gen x => d x
  | _, .join a b | _, .meet a b => footprint d a ∪ footprint d b
  | _, .push _ a | _, .pull _ a => footprint d a

theorem localize (d : Λ → Finset ι) {s : Finset ι} (a : Term Λ n)
    (e : footprint d a ⊆ s) :
    ∃ b : Term {x // d x ⊆ s} n, b.reindex Subtype.val = a := by
  induction a with
  | zero n => exact ⟨.zero n,rfl⟩
  | all n => exact ⟨.all n,rfl⟩
  | gen i => exact ⟨.gen ⟨i,e⟩,rfl⟩
  | join a b i j | meet a b i j =>
    rw [footprint,Finset.union_subset_iff] at e
    obtain ⟨x,rfl⟩ := i e.1
    obtain ⟨y,rfl⟩ := j e.2
    first | exact ⟨.join x y,rfl⟩ | exact ⟨.meet x y,rfl⟩
  | push t a i | pull t a i =>
    obtain ⟨x,rfl⟩ := i e
    first | exact ⟨.push t x,rfl⟩ | exact ⟨.pull t x,rfl⟩

abbrev Rules (Λ : Type) := Term.Rules Λ Term.Valid

structure Atlas (ι Λ : Type) where
  home : Λ → Finset ι
  chart : Finset ι → Rules Λ
  agree : ∀ {s t : Finset ι}, s ⊆ t → ∀ {κ : Type} (f : κ → Λ),
    (∀ i, home (f i) ⊆ s) → ∀ {n} (a : Term κ n),
    (chart s).r (a.reindex f) = (chart t).r (a.reindex f)

namespace Atlas
variable (D : Atlas ι Λ)

def rank (a : Term Λ n) := (D.chart (footprint D.home a)).r a

theorem on_chart (a : Term Λ n) {s : Finset ι} (e : footprint D.home a ⊆ s) :
    D.rank a = (D.chart s).r a := by
  let t := footprint D.home a
  obtain ⟨b,hb⟩ := localize D.home (s := t) a (Finset.Subset.refl _)
  have m := D.agree e (fun x : {x // D.home x ⊆ t} => x.val) (fun i => i.property) b
  rw [hb] at m
  exact m

def table : Rules Λ where
  r := D.rank
  zero m := (D.chart ∅).zero m
  norm m := (D.chart ∅).norm m
  mono := by
    intro k a b e
    let s := footprint D.home a ∪ footprint D.home b
    rw [D.on_chart (s := s) a Finset.subset_union_left,
      D.on_chart (s := s) b Finset.subset_union_right]
    exact (D.chart _).mono e
  modular a b := by
    let s := footprint D.home a ∪ footprint D.home b
    rw [D.on_chart (s := s) a Finset.subset_union_left,
      D.on_chart (s := s) b Finset.subset_union_right]
    exact (D.chart s).modular a b
  matrix t a b := by
    let s := footprint D.home a ∪ footprint D.home b
    rw [D.on_chart (s := s) a Finset.subset_union_left,
      D.on_chart (s := s) b Finset.subset_union_right]
    exact (D.chart s).matrix t a b

theorem unique (R : Rules Λ) (e : ∀ {n} (a : Term Λ n) (s : Finset ι),
    footprint D.home a ⊆ s → R.r a = (D.chart s).r a) (a : Term Λ n) :
    R.r a = D.table.r a := e a _ (Finset.Subset.refl _)

theorem overlap (a : Term Λ n) {s t : Finset ι} (l : footprint D.home a ⊆ s)
    (r : footprint D.home a ⊆ t) : (D.chart s).r a = (D.chart t).r a :=
  (D.on_chart a l).symm.trans (D.on_chart a r)

#print axioms localize
#print axioms on_chart
#print axioms table
#print axioms unique
#print axioms overlap
end Atlas
end
end Graviterra.Scope
