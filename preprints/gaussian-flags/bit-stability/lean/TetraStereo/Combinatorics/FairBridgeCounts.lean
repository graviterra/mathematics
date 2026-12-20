import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic

/-! # Oriented fair questions and their complete joint tables -/
namespace Graviterra.FairBridge
open Fintype
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] (f g : X → Bool)

def size (a : Bool) := (Finset.univ.filter fun x => f x = a).card
def Fair := size f true = size f false
def cell (a b : Bool) := Finset.univ.filter fun x => f x = a ∧ g x = b
def mismatch := (Finset.univ.filter fun x => f x ≠ g x).card

theorem total : size f true + size f false = card X := by
  simpa [size] using (Finset.univ.card_filter_add_card_filter_not (fun x => f x = true))

theorem row (a : Bool) : (cell f g a true).card + (cell f g a false).card = size f a := by
  simpa [cell,size,Finset.filter_filter] using
    (Finset.univ.filter fun x => f x = a).card_filter_add_card_filter_not (fun x => g x = true)

theorem col (a : Bool) : (cell f g true a).card + (cell f g false a).card = size g a := by
  simpa [cell, and_comm] using row g f a

theorem offdiag : mismatch f g = (cell f g true false).card + (cell f g false true).card := by
  have e : (Finset.univ.filter fun x => f x ≠ g x) =
      cell f g true false ∪ cell f g false true := by
    ext x
    simp only [cell,Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and]
    cases f x <;> cases g x <;> decide
  unfold mismatch
  rw [e, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun x hx hy => (show true ≠ false by decide)
    ((Finset.mem_filter.mp hx).2.1.symm.trans (Finset.mem_filter.mp hy).2.1)

theorem fair_counts (hf : Fair f) (hg : Fair g) :
    2 * (cell f g true false).card = mismatch f g ∧
    2 * (cell f g false true).card = mismatch f g ∧
    2 * (cell f g true true).card + mismatch f g = card X ∧
    2 * (cell f g false false).card + mismatch f g = card X := by
  unfold Fair at hf hg
  have := total f
  have := total g
  have := row f g true
  have := row f g false
  have := col f g true
  rw [offdiag]
  omega

theorem match_pair (u v : X → Bool) (hf : Fair f) (hg : Fair g)
    (hu : Fair u) (hv : Fair v) (r : mismatch f g = mismatch u v) :
    ∃ p : Equiv.Perm X, ∀ x, u (p x) = f x ∧ v (p x) = g x := by
  have count (a b : Bool) : (cell f g a b).card = (cell u v a b).card := by
    have := fair_counts f g hf hg
    have := fair_counts u v hu hv
    cases a <;> cases b <;> omega
  let F := fun x => (f x, g x)
  let U := fun x => (u x, v x)
  have eq (z : Bool × Bool) : card {x // F x = z} = card {x // U x = z} := by
    rcases z with ⟨a,b⟩
    simpa only [F,U,card_subtype,Prod.mk.injEq] using count a b
  let E := fun z => Fintype.equivOfCardEq (eq z)
  exact ⟨Equiv.ofFiberEquiv E,fun x => Prod.mk.inj (Equiv.ofFiberEquiv_map E x)⟩

#print axioms fair_counts
#print axioms match_pair
end
end Graviterra.FairBridge
