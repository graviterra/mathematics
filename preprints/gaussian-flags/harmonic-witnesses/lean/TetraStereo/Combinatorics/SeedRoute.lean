import TetraStereo.Combinatorics.SeedDiagram
import TetraStereo.Combinatorics.AlphabetPlacementCoherence
import Mathlib.Data.Nat.Pairing

/-! Actual injection of every original block into the first positions of
its padded copy chart. Different blocks can have different copy counts. -/
namespace Graviterra.Seed
open SignedOrbit SignedSelection AlphabetPlacement
noncomputable section

def slot (i : ℕ) : ℕ ↪ ℕ :=
  ⟨Nat.pair i,fun _ _ h => (Nat.pair_eq_pair.mp h).2⟩

theorem slotsApart {i j : ℕ} (h : i ≠ j) (s t : Finset ℕ) :
    Disjoint (s.map (slot i)) (t.map (slot j)) := by
  refine Finset.disjoint_left.mpr fun x a b => ?_
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp a
  obtain ⟨r,_,e⟩ := Finset.mem_map.mp b
  exact h (Nat.pair_eq_pair.mp e).1.symm

variable (P : Placement) {m : ℕ}

abbrev Ix (P : Placement) (m : ℕ) := Fin P.count × Fin m

def src (a : Ix P m) := (P.source a.1).map (slot a.2.val)

def col (a : Ix P m) : Σ i, Fin (P.copies i) :=
  ⟨a.1,⟨a.2.val % P.copies a.1,Nat.mod_lt _ (P.positive _)⟩⟩

def lane (a : Ix P m) := a.2.val / P.copies a.1

def dst (a : Ix P m) := (P.target (col P a)).map (slot (lane P a))

theorem laneBound (a : Ix P m) : lane P a < m :=
  (Nat.div_le_self _ _).trans_lt a.2.isLt

theorem recover (a : Ix P m) :
    (col P a).2.val + P.copies (col P a).1 * lane P a = a.2.val := Nat.mod_add_div _ _

theorem srcSeparate : Pairwise (fun a b : Ix P m => Disjoint (src P a) (src P b)) := by
  intro a b ne
  by_cases h : a.2.val = b.2.val
  · unfold src
    rw [h]
    exact (Finset.disjoint_map _).mpr (P.separate fun e => ne (Prod.ext e (Fin.ext h)))
  exact slotsApart h _ _

theorem dstSeparate : Pairwise (fun a b : Ix P m => Disjoint (dst P a) (dst P b)) := by
  intro a b ne
  by_cases h : lane P a = lane P b
  · unfold dst
    rw [h]
    refine (Finset.disjoint_map _).mpr (P.fresh fun e => ne ?_)
    refine Prod.ext (congrArg Sigma.fst e) (Fin.ext ?_)
    rw [← recover P a,← recover P b,h,e]
  exact slotsApart h _ _

#print axioms srcSeparate
#print axioms dstSeparate
#print axioms laneBound
end
end Graviterra.Seed
