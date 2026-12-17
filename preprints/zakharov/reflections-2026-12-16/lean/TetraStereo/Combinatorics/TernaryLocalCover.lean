import TetraStereo.Combinatorics.TernaryTriangle

/-! # A sparse sumset obstruction in the actual support of a new label

The support is free to depend on the target and the modulus. The output
is one fixed subset failing the intrinsic configuration test after insertion.
-/
namespace Zakharov.LocalCover
open Finset EmptySimplexPacking
open scoped Classical
variable {ι : Type} {d k : ℕ}

/-- We only need coverage for unboundedly many primes, in fact for each target
the small support is allowed to be different. -/
def Covers (A : Configuration ι d) (k : ℕ) : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ (m+1).Prime ∧
    ∀ y : Fin d → ZMod (m+1), ∃ s : Finset ι, s.card ≤ k ∧
      ∃ f : Fin m → s, (∑ i, reduce (m+1) A (f i)) = y

def insertAt (A : Configuration ι d) (s : Finset ι) (t : ℤ) (q : Fin d → ℤ) :
    Configuration (Option s) d
  | none => q
  | some i => fun j => t * A i j

theorem obstruction {A : Configuration ι d} [Fintype ι] (sat : Covers A k)
    {t : ℤ} (nz : t ≠ 0) (q : Fin d → ℤ) :
    ∃ s : Finset ι, s.card ≤ k ∧ ¬ UnitConfig (insertAt A s t q) := by
  by_contra! all
  have bound (s : Finset ι) : ∃ M : ℕ, ∀ p ≥ M, p.Prime → s.card ≤ k →
      Hollow p (reduce p (insertAt A s t q)) := by
    by_cases h : s.card ≤ k
    · obtain ⟨M,hM⟩ := finite_eventual_reduction (all s h)
      exact ⟨M,fun p hp pr _ => hM p hp pr⟩
    exact ⟨0,fun _ _ _ small => (h small).elim⟩
  choose M hM using bound
  obtain ⟨m,large,prime,fill⟩ := sat (max t.natAbs (univ.sup M))
  letI : Fact (m+1).Prime := ⟨prime⟩
  have nonzero : (t : ZMod (m+1)) ≠ 0 := by
    intro h
    have le := Int.natAbs_le_of_dvd_ne_zero
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) nz
    rw [Int.natAbs_natCast] at le
    omega
  obtain ⟨s,small,f,eq⟩ := fill (fun j => -(q j : ZMod (m+1)) / t)
  have big : M s ≤ univ.sup M := le_sup (mem_univ s)
  let g : Fin (m+1) → Option s := Fin.cons none (fun i => some (f i))
  have sumzero : (∑ i, reduce (m+1) (insertAt A s t q) (g i)) = 0 := by
    rw [Fin.sum_univ_succ]
    funext j
    have e := congrFun eq j
    simp only [sum_apply,reduce] at e
    simp only [g, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, sum_apply,
      reduce,insertAt,Int.cast_mul,←mul_sum,Pi.zero_apply]
    rw [e,mul_div_cancel₀ _ nonzero,add_neg_cancel]
  have hm : 0 < m := by have := prime.two_le; omega
  have bad := hM s (m+1) (by omega) prime small g sumzero 0 (Fin.succ ⟨0,hm⟩)
  simp only [g,Fin.cons_zero,Fin.cons_succ] at bad
  cases bad

assert_kernel_only obstruction
#print axioms Zakharov.LocalCover.obstruction

end Zakharov.LocalCover
