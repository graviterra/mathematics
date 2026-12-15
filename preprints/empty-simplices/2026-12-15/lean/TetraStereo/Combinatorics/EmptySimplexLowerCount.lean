import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import TetraStereo.Combinatorics.EmptySimplexGeometry

/-!
# Counting the lattice points of every dilation

In the homogeneous integer model each point decomposes uniquely into
a least nonnegative representative of its residue and a multiset of vertices.
This gives the exact coefficient formula for the Ehrhart numerator.
-/

namespace EmptySimplex

open Finset

variable {n m : ℕ}

/-- Residues of height j. -/
abbrev Layer (S : Simplex n) (j : ℕ) :=
  {c : Fin n → ZMod S.D // c ∈ S.H ∧ (∑ i, (c i).val) = j * S.D}

/-- One residue and a multiset of the remaining vertex summands. -/
abbrev Decomposition (S : Simplex n) (m : ℕ) :=
  Σ j : Fin (m+1), Layer S j.val × Sym (Fin n) (m-j.val)

/-- Multiplicities become the integer multiples of the vertices D e_i. -/
def compose (S : Simplex n) (m : ℕ) :
    Decomposition S m → {x // Point S m x}
  | ⟨j, c, t⟩ =>
    ⟨fun i => (c.val i).val + S.D * (t : Multiset (Fin n)).count i, by
      constructor
      · have card : (∑ i, (t : Multiset (Fin n)).count i) = m - j.val :=
          (Multiset.sum_count_eq_card (fun i _ => mem_univ i)).trans t.2
        rw [sum_add_distrib, c.property.2, ← mul_sum, card, Nat.mul_comm S.D,
          ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)]
      · have eqn : (fun i => (((c.val i).val + S.D *
            (t : Multiset (Fin n)).count i : ℕ) : ZMod S.D)) = c.val := by
          funext i
          simp
        rw [eqn]
        exact c.property.1⟩

theorem compose_injective (S : Simplex n) (m : ℕ) :
    Function.Injective (compose S m) := by
  rintro ⟨j, c, t⟩ ⟨k, d, u⟩ he
  have co (i) := congrFun (congrArg Subtype.val he) i
  change ∀ i, (c.val i).val + S.D * (t : Multiset (Fin n)).count i =
    (d.val i).val + S.D * (u : Multiset (Fin n)).count i at co
  have e : c.val = d.val := by
    funext i
    have := congrArg (fun x : ℕ => (x : ZMod S.D)) (co i)
    simpa using this
  have hj : j = k := by
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_right S.pos
    rw [← c.property.2, ← d.property.2, e]
  subst k
  have hcd : c = d := Subtype.ext e
  subst d
  have htu : t = u := by
    apply Sym.ext
    apply Multiset.ext.mpr
    intro i
    exact Nat.eq_of_mul_eq_mul_left S.pos (Nat.add_left_cancel (co i))
  subst u
  rfl

theorem compose_surjective (S : Simplex n) (m : ℕ) :
    Function.Surjective (compose S m) := by
  rintro ⟨x,hx⟩
  let c : Fin n → ZMod S.D := fun i => ↑(x i)
  let w : Fin n → ℕ := fun i => x i / S.D
  have split (i) : (c i).val + S.D * w i = x i := by
    simp only [c, w, ZMod.val_natCast, Nat.mod_add_div]
  obtain ⟨j,hj⟩ := height_integral (S.degree c hx.2)
  have total : j + ∑ i, w i = m := by
    apply Nat.eq_of_mul_eq_mul_left S.pos
    rw [Nat.mul_add, ← hj, mul_sum, ← sum_add_distrib, Nat.mul_comm S.D m, ← hx.1]
    exact sum_congr rfl (fun i _ => split i)
  let t : Sym (Fin n) (m-j) :=
    ⟨∑ i, Multiset.replicate (w i) i, by
      rw [Multiset.card_sum]
      simp only [Multiset.card_replicate]
      omega⟩
  have count (i : Fin n) : (t : Multiset (Fin n)).count i = w i := by
    change Multiset.count i (∑ l, Multiset.replicate (w l) l) = w i
    rw [Multiset.count_sum']
    simp [Multiset.count_replicate]
  refine ⟨⟨⟨j, by omega⟩, ⟨c, hx.2, hj.trans (Nat.mul_comm _ _)⟩, t⟩, ?_⟩
  apply Subtype.ext
  funext i
  change (c i).val + S.D * (t : Multiset (Fin n)).count i = x i
  rw [count, split]

/-- The two descriptions are equivalent including at dilation zero. -/
noncomputable def decompositionEquiv (S : Simplex n) (m : ℕ) :
    Decomposition S m ≃ {x // Point S m x} :=
  Equiv.ofBijective (compose S m) ⟨compose_injective S m, compose_surjective S m⟩

/-- Coefficients of the generating function obtained by summing over all layers. -/
theorem point_count (S : Simplex (n+1)) (m : ℕ) :
    Nat.card {x // Point S m x} =
      ∑ j ∈ range (m+1), Nat.card (Layer S j) * (m-j+n).choose n := by
  classical
  rw [← Nat.card_congr (decompositionEquiv S m), Nat.card_eq_fintype_card]
  unfold Decomposition
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_prod, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  rw [show n+1+(m-i.val)-1=m-i.val+n by omega, Nat.choose_symm_add]

assert_kernel_only compose_injective
assert_kernel_only compose_surjective
assert_kernel_only point_count

end EmptySimplex
