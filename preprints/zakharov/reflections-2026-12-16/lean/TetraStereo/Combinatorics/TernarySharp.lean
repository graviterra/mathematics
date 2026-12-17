import TetraStereo.Combinatorics.TernaryCollapse

/-! # Exact dimension reduction for arbitrary two-point fibers -/
namespace Zakharov.Lattice.Ternary
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} {d : ℕ}
variable {X : Configuration (ι × Bool) (d+1)} {k : Fin (d+1)}
    {u : Fin (d+1) → ℤ} {Y : Configuration ι d}

theorem expand_lattice (same : Bundled X k u Y)
    (ne : ∀ i, X (i,true) k ≠ X (i,false) k)
    (hy : UnitConfig Y) : UnitConfig X := by
  intro w hw
  have fixed (a b) : (w.left a).1 = (w.left b).1 := by
    by_contra diff
    let v : Comparison ι := {
      len := w.len, left := fun i => (w.left i).1, mixed := ⟨a,b,diff⟩,
      terms := w.terms, right := fun i => (w.right i).1,
      support := fun j => by
        obtain ⟨i,e⟩ := w.support j
        exact ⟨i,congrArg Prod.fst e⟩
      coeff := w.coeff, mass := w.mass }
    apply hy v
    intro l
    change w.agrees (fun x => Y x.1 l)
    apply (((hw (k.succAbove l)).scale (u k)).plus ((hw k).scale (-u (k.succAbove l)))).congr
    intro i
    rw [same (w.left i).1 (w.left i).2 l]
    simp only [Prod.mk.eta,neg_mul,sub_eq_add_neg]
  obtain ⟨a,b,diff⟩ := w.mixed
  let z := (w.left a).1
  let bit (x : ι × Bool) : ℤ := if x.2 then 1 else 0
  have rule : w.agrees bit := by
    apply Comparison.agrees.cancel (sub_ne_zero.mpr (ne z))
    apply ((hw k).plus (w.constant (-X (z,false) k))).congr
    intro i
    have e : w.left i = (z,(w.left i).2) := Prod.ext (fixed i a) rfl
    rw [e]
    cases (w.left i).2 <;> simp [bit,sub_eq_add_neg]
  have all := rule.integral.binary (fun i => by simp [bit])
  apply diff
  refine Prod.ext (fixed a b) ?_
  have e : bit (w.left a) = bit (w.left b) := by
    rcases all with h|h <;> exact (h a).trans (h b).symm
  cases ha : (w.left a).2 <;> cases hb : (w.left b).2 <;> simp_all only [bit,
    Bool.false_eq_true, ↓reduceIte,zero_ne_one,one_ne_zero]

theorem collapse_iff [Fintype ι] (hu : u k ≠ 0) (same : Bundled X k u Y)
    (ne : ∀ i, X (i,true) k ≠ X (i,false) k) :
    UnitConfig X ↔ UnitConfig Y :=
  ⟨collapse_lattice hu same,expand_lattice same ne⟩

theorem parallel_attained (d : ℕ) (h : Fin (L d) → Bool → ℤ)
    (ne : ∀ i, h i true ≠ h i false) :
    ∃ Z : Configuration (Fin (L d) × Bool) (d+1), UnitConfig Z ∧
      Parallel Z 0 (Pi.single 0 1) ∧ ∀ i b, Z (i,b) 0 = h i b := by
  obtain ⟨Y,hy⟩ := lAttained d
  let Z : Configuration (Fin (L d) × Bool) (d+1) := fun x =>
    Fin.cons (h x.1 x.2) (Y x.1)
  have same : Bundled Z 0 (Pi.single 0 1) Y := by
    intro i t l
    simp [Z]
  refine ⟨Z,expand_lattice same (by simpa [Z] using ne) hy,?_,by simp [Z]⟩
  intro i j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => simp [Z]

assert_kernel_only expand_lattice
assert_kernel_only collapse_iff
assert_kernel_only parallel_attained
#print axioms Zakharov.Lattice.Ternary.collapse_iff
#print axioms Zakharov.Lattice.Ternary.parallel_attained
end Zakharov.Lattice.Ternary
