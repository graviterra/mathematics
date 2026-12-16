import TetraStereo.Combinatorics.UniversalRecoverComparableSample
import TetraStereo.Combinatorics.UniversalRecoverIncomparable

/-! # When a single pair determines the price of identifying every stabilizer -/
namespace TetraStereo.Combinatorics.Universal.Recover


open Finset
variable {m n p q d : ℕ} {L : Fin m → ℕ} {A : Set ℕ} {x : ℕ → Bool}

/-- Exact distance requirement on a specified set of candidate fundamental periods. -/
def Distinguishes (A : Set ℕ) (d : ℕ) (L : Fin m → ℕ) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Probes d p q L

/-- Once the largest candidate is a multiple of all the others, even just
one proper competitor forces full sampling, to the same depth at each residue. -/
theorem all_iff (hp : 2 ≤ p) (pa : p ∈ A) (na : n ∈ A)
    (lt : p < n) (div : ∀ r ∈ A, r ∣ n) :
    Distinguishes A d L ↔ ∀ a : ℕ, a < n → d ≤ visits L n a := by
  constructor
  · intro h
    exact (probes_iff hp (div p pa) lt).mp (h p pa n na lt.ne)
  intro h i hi j hj ne u v hu hv
  exact visits_separate h (by omega) hu.1 hv.1 (div i hi) (div j hj)
    (fun eq => ne (hu.unique (eq.symm ▸ hv)))

theorem least_all (hp : 2 ≤ p) (pa : p ∈ A) (na : n ∈ A)
    (lt : p < n) (div : ∀ r ∈ A, r ∣ n) (d : ℕ) :
    IsLeast {m | ∃ L : Fin m → ℕ, Distinguishes A d L} (d*n) := by
  refine ⟨⟨Reading.stepBy (d*n) 1,(all_iff hp pa na lt div).mpr
    (fun a ha => visits_step (by omega) a ha d)⟩,?_⟩
  rintro m ⟨L,h⟩
  exact probes_min (h p pa n na lt.ne) hp (div p pa) lt

def divisors (n : ℕ) := {r : ℕ | 2 ≤ r ∧ r ∣ n}

theorem all_210 (d : ℕ) :
    IsLeast {m | ∃ L : Fin m → ℕ, Distinguishes (divisors 210) d L} (d*210) :=
  least_all (p := 2) (A := divisors 210) (n := 210) (by decide) ⟨by decide, by decide⟩ ⟨by decide,dvd_rfl⟩
    (by decide) (fun _ h => h.2) d

theorem all_decodes (e s : ℕ) :
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ u v, Primitive i u → Primitive j v →
      ¬ MaskedOn univ e e s (u ∘ L) (v ∘ L)) ↔ Distinguishes A (2*e+s+1) L := by
  simp only [probes_erasure,Distinguishes,two_mul]

/-- A decision transcript that certifies a proper period against all words
of the full period. S is the set of registered sites actually inspected. -/
def Certifies (n p : ℕ) (x : ℕ → Bool) (S : Finset ℕ) : Prop :=
  ∀ r, r ∣ n → ∀ y, Primitive r y → (∀ a ∈ S, x a = y a) → p = r

theorem full_transcript (h : Primitive p x) (pn : p ∣ n) (lt : p < n)
    {S : Finset ℕ} (sub : S ⊆ range n) (cert : Certifies n p x S) : S = range n := by
  refine Subset.antisymm sub ?_
  intro a ha
  by_contra miss
  apply lt.ne
  apply cert n dvd_rfl _ (flip_primitive h.1 pn lt a)
  intro i hi
  by_contra diff
  have eq := (flip_diff n a i x).mp diff
  rw [Nat.mod_eq_of_lt (mem_range.mp (sub hi)),Nat.mod_eq_of_lt (mem_range.mp ha)] at eq
  exact miss (eq ▸ hi)

assert_kernel_only all_iff
assert_kernel_only least_all
assert_kernel_only all_210
assert_kernel_only all_decodes
assert_kernel_only full_transcript
end TetraStereo.Combinatorics.Universal.Recover
