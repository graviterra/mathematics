import TetraStereo.Combinatorics.TernaryRecurs

/-! # Unrestricted lengths in a parallel family of chords -/
namespace Zakharov.Lattice.Ternary
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} {d : ℕ} [Fintype ι]
variable {X : Configuration (ι × Bool) (d+1)} {k : Fin (d+1)}
    {u : Fin (d+1) → ℤ} {Y : Configuration ι d}

theorem collapse_lattice (hu : u k ≠ 0) (same : Bundled X k u Y)
    (hx : UnitConfig X) : UnitConfig Y := by
  intro w hw
  obtain ⟨M,stop⟩ := comparison_eventually (X:=Y) w hw
  obtain ⟨N,good⟩ := finite_eventual_reduction hx
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max (max M N) ((u k).natAbs + 1))
  letI := Fact.mk pr
  let dir (l) := (u l : ZMod p)
  have nz : dir k ≠ 0 := by
    intro eq
    have le := Int.natAbs_le_of_dvd_ne_zero
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq) hu
    rw [Int.natAbs_natCast] at le
    omega
  have proj : Bundled (reduce p X) k dir (reduce p Y) := by
    intro i t l
    simp only [reduce,dir,same i t l,Int.cast_sub,Int.cast_mul]
  exact stop p (by omega) (collapse_prime nz proj (good p (by omega) pr))

def Parallel (X : Configuration (ι × Bool) (d+1)) (k : Fin (d+1))
    (u : Fin (d+1) → ℤ) : Prop :=
  ∀ i j, u k * (X (i,true) j - X (i,false) j) = u j * (X (i,true) k - X (i,false) k)

theorem parallel_bound (hu : u k ≠ 0) (dir : Parallel X k u) (hx : UnitConfig X) :
    Fintype.card ι ≤ L d := by
  let proj : Configuration ι d := fun i l =>
    u k * X (i,false) (k.succAbove l) - u (k.succAbove l) * X (i,false) k
  have b : Bundled X k u proj := by
    intro i t l
    cases t
    · rfl
    · unfold proj
      linear_combination -dir i (k.succAbove l)
  have hy := collapse_lattice hu b hx
  exact le_csSup (lBounded d) (show Fintype.card ι ∈ lSizes d from
    ⟨_,unit_reindex hy (Fintype.equivFin ι).symm.toEmbedding⟩)

theorem parallel_nine {Z : Configuration (ι × Bool) 4} {j : Fin 4} {w : Fin 4 → ℤ}
    (hu : w j ≠ 0) (dir : Parallel Z j w) (hx : UnitConfig Z) :
    Fintype.card ι ≤ 9 := by
  exact (parallel_bound hu dir hx).trans_eq three_exact

assert_kernel_only collapse_lattice
assert_kernel_only parallel_bound
assert_kernel_only parallel_nine
#print axioms Zakharov.Lattice.Ternary.parallel_bound
#print axioms Zakharov.Lattice.Ternary.parallel_nine
end Zakharov.Lattice.Ternary
