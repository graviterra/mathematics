import TetraStereo.Combinatorics.ShortKernelTree
import TetraStereo.Combinatorics.ShortKernelModel
import TetraStereo.Combinatorics.ShortKernelRank

/-!
# A common kernel of bounded equations transfers a whole configuration

At most 126 variables are needed, regardless of how many linear equations
were assembled. The equations need only contain the affine functions
on the original points and have nullity at most d+1.
-/
namespace Zakharov.Last
open Short Finset EmptySimplexPacking
open scoped Classical

variable {I J K L : Type} [Fintype I] [Fintype J] [Field K] [Field L]
  {n d p q : ℕ} {A : Matrix I J ℤ}

def Compatible (K : Type) [Field K] (A : Matrix I J ℤ) : Prop :=
  (A.map (Int.castRingHom K)).rank = (A.map (Int.castRingHom ℚ)).rank ∧
  ∀ (H : Type) [Fintype H] (f : H → J) (r : H → ℤ), (∀ i, (r i).natAbs ≤ 2^2685) →
    (Extends K A f r ↔ Extends ℚ A f r)

omit [Fintype I] in
theorem compatible_Q (A : Matrix I J ℤ) : Compatible ℚ A :=
  ⟨rfl,fun _ _ _ _ _ => Iff.rfl⟩

theorem compatible_prime [Fact p.Prime] (hp : 2^1048576 < p)
    (hc : Fintype.card J ≤ 126) (hb : ∀ i j, (A i j).natAbs ≤ 2^2685) :
    Compatible (ZMod p) A := by
  refine ⟨rank_iff hp A (hc.trans (by decide)) hb,?_⟩
  intro H _ f r hr
  rw [pinned_iff,pinned_iff]
  apply system_iff hp _ hc
  · rintro (i|i) j
    · exact hb i j
    · change (if f i = j then (1:ℤ) else 0).natAbs ≤ _
      split <;> decide +kernel
  · rintro (i|i)
    · exact Nat.zero_le _
    · exact hr i

theorem Equations.transfer {X : J → Fin d → K} (h : Equations X A)
    (hk : Compatible K A) (hl : Compatible L A) :
    ∃ Y : J → Fin d → L, Equations Y A ∧ RowsTransfer X Y := by
  have hm (i) : ∑ j, A.map (Int.castRingHom L) i j = 0 := by
    simpa [Matrix.map_apply] using congrArg (Int.cast (R:=L)) (h.2.1 i)
  have hd := h.2.2.2
  rw [hk.1,← hl.1] at hd
  obtain ⟨Y,hY,gen⟩ := kernel_exact _ hm hd
  refine ⟨Y,⟨h.1,h.2.1,hY,hd⟩,?_⟩
  intro H _ f r hr hx
  obtain ⟨x,he,hv⟩ := (hl.2 H f r hr).mpr ((hk.2 H f r hr).mp (h.extend f r hx))
  obtain ⟨c,u,hc⟩ := gen x he
  exact ⟨c,u,fun i => (hv i).symm.trans (hc (f i))⟩

theorem Equations.all_sizes {A : Matrix I (Fin n) ℤ}
    {X : Fin n → Fin 5 → K} (h : Equations X A) (hk : Compatible K A)
    (hn : n ≤ 126) (T : Tree 126 5 (Fin n)) (hx : T.fits X) :
    n ≤ Zakharov.L 5 ∧ ∀ q : ℕ, q.Prime → 2^1048576 < q → n ≤ weak q 5 := by
  constructor
  · obtain ⟨Y,_,hy⟩ := h.transfer hk (compatible_Q A)
    obtain ⟨Z,_,hz⟩ := T.integer Y (hy.fit T le_rfl id hx)
    exact lSizes_iff.mp ⟨Z,hz⟩
  · intro q pr hq
    letI : Fact q.Prime := ⟨pr⟩
    obtain ⟨Y,_,hy⟩ := h.transfer hk (compatible_prime hq (by simpa) h.1)
    exact (wSizes_iff pr).mp ⟨Y,T.hollow Y (hy.fit T le_rfl id hx) (by decide)
      ((cost_mono (by decide : 0 < 126) (by decide : 5 ≤ 6)).trans_lt (cost_lt (d:=4) le_rfl hq))⟩

theorem Equations.from_prime [Fact p.Prime] [Nontrivial (Fin n)]
    {A : Matrix I (Fin n) ℤ} {X : Fin n → Fin 5 → ZMod p}
    (h : Equations X A) (hp : 2^1048576 < p) (hx : Hollow p X) :
    n ≤ Zakharov.L 5 ∧ ∀ q : ℕ, q.Prime → 2^1048576 < q → n ≤ weak q 5 := by
  have hn := ((wSizes_iff Fact.out).mp ⟨X,hx⟩).trans (MomentFive.weak_bound_five Fact.out)
  obtain ⟨T,ht⟩ := prime_tree hx (by simpa using hn) (cost_lt (d:=4) le_rfl hp)
  exact h.all_sizes (compatible_prime hp (by simpa) h.1) hn T ht

theorem Equations.from_lattice [Nontrivial (Fin n)]
    {A : Matrix I (Fin n) ℤ} {X : Configuration (Fin n) 5}
    (h : Equations (fun i j => (X i j : ℚ)) A) (hx : UnitConfig X) :
    ∀ q : ℕ, q.Prime → 2^1048576 < q → n ≤ weak q 5 := by
  have hn := (lSizes_iff.mp ⟨X,hx⟩).trans MomentFive.lattice_bound_five
  obtain ⟨T,ht⟩ := rational_tree hx (by simpa using hn : Fintype.card (Fin n) ≤ 126)
  exact (h.all_sizes (compatible_Q A) hn T ht).2

assert_kernel_only compatible_prime
assert_kernel_only Equations.transfer
assert_kernel_only Equations.from_prime
assert_kernel_only Equations.from_lattice
#print axioms Zakharov.Last.Equations.from_prime
end Zakharov.Last
