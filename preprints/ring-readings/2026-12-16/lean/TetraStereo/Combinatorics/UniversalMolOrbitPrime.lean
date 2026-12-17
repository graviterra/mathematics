import TetraStereo.Combinatorics.UniversalMolOrbitRadicalCount
import TetraStereo.Combinatorics.UniversalRailFieldBase
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin

/-! # Prime roots give full sign orbits of every finite size

A designated prime divides the product on a nonempty selection exactly
once. The square obstruction already used for radical fields rules out
a rational product of the selected roots. Thus there are no sign checks
apart from the empty selection, and every sign vector occurs.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.OrbitRadical
open Universal.Rail
noncomputable section

variable {ι : Type} (p : ι → ℕ)

def primeRoots (i : ι) := Real.sqrt (p i : ℝ)

theorem primeRoots_pos (hp : ∀ i, (p i).Prime) (i : ι) :
    0 < primeRoots p i :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hp i).pos)

theorem primeRoots_sq (i : ι) : primeRoots p i ^ 2 = (p i : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

theorem primeRoots_base (i : ι) : primeRoots p i ^ 2 ∈ (⊥ : Subfield ℝ) := by
  rw [primeRoots_sq]
  exact natCast_mem _ _

theorem prime_independent (hp : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (T : Finset ι) (h : (∏ i ∈ T, primeRoots p i) ∈ (⊥ : Subfield ℝ)) : T = ∅ := by
  classical
  by_contra ne
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ne
  have nodiv : ¬ p i ∣ ∏ j ∈ T.erase i, p j := by
    apply (hp i).prime.not_dvd_finset_prod
    intro j hj div
    have eq := (Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp div
    exact (Finset.mem_erase.mp hj).1 (inj eq.symm)
  have bot : (⊥ : Subfield ℝ) ≤ (roots ∅).toSubfield := bot_le
  apply no_square (S := ∅) (by simp) (hp i) (by simp) nodiv (bot h)
  rw [Finset.mul_prod_erase T p hi,← Finset.prod_pow]
  simp only [primeRoots_sq,Nat.cast_prod]

theorem prime_flips [Finite ι] (hp : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (u : ι → ℝ) (hu : ∀ i, u i = 1 ∨ u i = -1) :
    ∃ g : Aut ⊥ (primeRoots p), flip ⊥ (primeRoots p) g = u := by
  apply (valid_iff ⊥ _ (primeRoots_base p) u).mpr
  refine ⟨hu,fun i e => ((primeRoots_pos p hp i).ne' e).elim,?_⟩
  intro T _ known
  rw [prime_independent p hp inj T known,Finset.prod_empty]

theorem prime_count [Finite ι] (hp : ∀ i, (p i).Prime) (inj : Function.Injective p) :
    Nat.card (Aut ⊥ (primeRoots p)) = 2 ^ Nat.card ι := by
  classical
  letI := Fintype.ofFinite ι
  have only : checks ⊥ (primeRoots p) Finset.univ = {∅} := by
    ext T
    simp only [checks,Finset.mem_filter,Finset.mem_powerset,Finset.mem_singleton]
    exact ⟨fun h => prime_independent p hp inj T h.2,by rintro rfl; simp⟩
  have d := degree ⊥ _ (primeRoots_base p) Finset.univ
    (fun i => iff_of_true (Finset.mem_univ _) (primeRoots_pos p hp i).ne')
  rw [aut_count ⊥ _ (primeRoots_base p)]
  simpa [only,Nat.card_eq_fintype_card] using d

theorem exists_prime_radicals (n : ℕ) :
    ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ (∀ i, r i ^ 2 ∈ (⊥ : Subfield ℝ)) ∧
      (∀ i, ∃ p : ℕ, p.Prime ∧ r i ^ 2 = (p : ℝ)) ∧
      (∀ u : Fin n → ℝ, (∀ i, u i = 1 ∨ u i = -1) → ∃ g : Aut ⊥ r, flip ⊥ r g = u) := by
  let e : Fin n ↪ Nat.Primes := Fin.valEmbedding.trans (Infinite.natEmbedding Nat.Primes)
  let f : Fin n → ℕ := fun i => (e i).val
  have hp : ∀ i, (f i).Prime := fun i => (e i).property
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  exact ⟨primeRoots f,primeRoots_pos f hp,primeRoots_base f,
    fun i => ⟨f i,hp i,primeRoots_sq f i⟩,prime_flips f hp inj⟩

assert_kernel_only primeRoots_pos
assert_kernel_only primeRoots_sq
assert_kernel_only primeRoots_base
assert_kernel_only prime_independent
assert_kernel_only prime_flips
assert_kernel_only prime_count
assert_kernel_only exists_prime_radicals
end
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.OrbitRadical
