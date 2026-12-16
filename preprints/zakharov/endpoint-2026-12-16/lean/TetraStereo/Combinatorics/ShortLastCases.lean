import TetraStereo.Combinatorics.ShortLastTransfer
import TetraStereo.Combinatorics.ShortSizes

/-!
# The low-rank alternative in either direction

The failure of transfer excludes *every* sufficiently independent
bounded frame, whether or not it was found by the tree construction.
-/
namespace Zakharov.Last
open Short EmptySimplexPacking

variable {n d p t : ℕ} {K : Type} [Field K]

def Root (X : Fin n → Fin d → K) (A : Matrix (Fin (t+1)) (Fin n) ℤ) : Prop :=
  Rows 126 A ∧ terminal A ∧ ∀ i, affine X (A.row i)

theorem rational_root [Nontrivial (Fin n)] {X : Configuration (Fin n) d}
    (hn : n ≤ 126) (hX : UnitConfig X) :
    ∃ t ≤ d, ∃ A : Matrix (Fin (t+1)) (Fin n) ℤ, Root (fun i j => (X i j : ℚ)) A := by
  obtain ⟨t,h,A,ha,hf,ht⟩ := rational_test hX (by simpa using hn : Fintype.card (Fin n) ≤ 126)
  exact ⟨t,h,A,ha,ht,hf⟩

theorem Root.frameQ {X : Fin n → Fin (d+1) → ℚ}
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (h : Root X A)
    (hd : d ≤ 4) (ht : d ≤ t) : HasFrame X :=
  from_rows X hd h.1 ht h.1.independent h.2.2

variable [Fact p.Prime]

theorem prime_root [Nontrivial (Fin n)] {X : Fin n → Fin (d+1) → ZMod p}
    (hd : d ≤ 4) (hn : n ≤ 126) (hp : 2^1048576 < p) (hX : Hollow p X) :
    ∃ t ≤ d+1, ∃ A : Matrix (Fin (t+1)) (Fin n) ℤ, Root X A := by
  obtain ⟨t,h,A,ha,hf,ht⟩ := prime_test hX (by simpa using hn) (cost_lt hd hp)
  exact ⟨t,h,A,ha,ht,hf⟩

theorem Root.frameP {X : Fin n → Fin (d+1) → ZMod p}
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (h : Root X A)
    (hd : d ≤ 4) (hp : 2^1048576 < p) (hle : t ≤ d+1) (ht : d ≤ t) : HasFrame X := by
  apply from_rows X hd h.1 ht _ h.2.2
  apply ShortMinors.independent_mod A _ h.1.bound h.1.independent
  rw [product]
  exact (cost_mono (by decide : 0 < 126) (Nat.le_succ_of_le hle)).trans_lt (cost_lt hd hp)

theorem to_lattice [Nontrivial (Fin n)] {X : Fin n → Fin (d+1) → ZMod p}
    (hd : d ≤ 4) (hn : n ≤ 126) (hp : 2^1048576 < p) (hX : Hollow p X)
    (hf : HasFrame X) : n ≤ L (d+1) := by
  obtain ⟨Y,_,hY⟩ := compress_prime hd (by simpa) hp hX hf
  exact lSizes_iff.mp ⟨Y,hY⟩

theorem to_prime [Nontrivial (Fin n)] {X : Configuration (Fin n) (d+1)}
    (hd : d ≤ 4) (hn : n ≤ 126) (hp : 2^1048576 < p) (hX : UnitConfig X)
    (hf : HasFrame (fun i j => (X i j : ℚ))) : n ≤ weak p (d+1) := by
  obtain ⟨Y,hs,hY⟩ := compress_rational hd (by simpa) hX hf
  exact (wSizes_iff Fact.out).mp ⟨_,hs.reduce hY hd hp⟩


assert_kernel_only prime_root
assert_kernel_only Root.frameP
assert_kernel_only to_lattice
assert_kernel_only to_prime
end Zakharov.Last
