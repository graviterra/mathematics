import TetraStereo.Combinatorics.UniversalRecoverUpper
import TetraStereo.Combinatorics.UniversalRecoverDistanceTop
import TetraStereo.Combinatorics.UniversalRecoverSparseOne
import TetraStereo.Combinatorics.UniversalRecoverSparseExact

/-! # Sharp fixed sampling bounds for unknown prime-period blocks -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Reading
open Finset Sparse

variable {m p q n s d : ℕ}

/-- A schedule may repeat indices. Only the residue at each candidate matters. -/
def project (L : Fin m → ℕ) (p : ℕ) [NeZero p] (i : Fin m) : Fin p := pos p (L i)

def Design (n d : ℕ) (L : Fin m → ℕ) : Prop :=
  ∀ (p q : ℕ) [NeZero p] [NeZero q], p.Prime → p ∣ n → q.Prime → q ∣ n → p < q →
    Separates d (project L p) (project L q)

def stepBy (m s : ℕ) (i : Fin m) : ℕ := s*i.val

variable {a b : ℕ}

/-- The three largest distinct prime factors are a,b,s. -/
structure Triple (n a b s : ℕ) : Prop extends TopPair n b s where
  ap : a.Prime
  an : a ∣ n
  ab : a < b
  prev : ∀ r : ℕ, r.Prime → r ∣ n → r < b → r ≤ a

theorem free (t : Triple n a b s) : Design n 1 (stepBy (a+b-1) s) := by
  intro p q _ _ hp pn hq qn lt
  have qs := t.toTopPair.upper hq qn
  have c := (Nat.coprime_primes hp t.rp).mpr (lt.trans_le qs).ne
  have pb := t.maximal p hp pn (lt.trans_le qs).ne
  have ap := t.ap.two_le
  by_cases h : q = s
  · subst q
    exact hidden_stride c (by omega)
  have qb := t.maximal q hq qn h
  have pa := t.prev p hp pn (lt.trans_le qb)
  exact exact_stride c ((Nat.coprime_primes hp hq).mpr lt.ne) (by omega)

theorem least_free (t : Triple n a b s) :
    IsLeast {m | ∃ L : Fin m → ℕ, Design n 1 L} (a+b-1) := by
  refine ⟨⟨_,free t⟩, ?_⟩
  rintro m ⟨L,h⟩
  letI : NeZero a := ⟨t.ap.ne_zero⟩
  letI : NeZero b := ⟨t.lp.ne_zero⟩
  letI : NeZero s := ⟨t.rp.ne_zero⟩
  exact exact_min t.ap.one_lt t.ab.le t.lt.le (h a b t.ap t.an t.lp t.ln t.ab)
    (h a s t.ap t.an t.rp t.rn (t.ab.trans t.lt)) (h b s t.lp t.ln t.rp t.rn t.lt)

theorem triple_210 : Triple 210 3 5 7 where
  toTopPair := top_210
  ap := by decide
  an := by decide
  ab := by decide
  prev := by
    intro r hr rn
    have := prime_210 hr rn
    simp at this
    omega

theorem fifteen : Design 210 3 (stepBy 15 7) := by
  intro p q _ _ hp pn hq qn lt
  have h : ∀ i ∈ ([2,3,5,7] : List ℕ), ∀ j ∈ ([2,3,5,7] : List ℕ), i < j →
      i.Coprime 7 ∧ i*3 ≤ 15 ∧
      (j ≠ 7 → j.Coprime 7 ∧ 3 + (i*j-15) ≤ gap (i*j) i j) := by decide
  obtain ⟨c,b,l⟩ := h p (prime_210 hp pn) q (prime_210 hq qn) lt
  by_cases eq : q = 7
  · subst q
    exact hidden_errors c b
  exact crop c (l eq).1 ((Nat.coprime_primes hp hq).mpr lt.ne)
    (dvd_mul_right p q) (dvd_mul_left q p) (l eq).2

theorem least_fifteen : IsLeast {m | ∃ L : Fin m → ℕ, Design 210 3 L} 15 := by
  refine ⟨⟨_,fifteen⟩, ?_⟩
  rintro m ⟨L,h⟩
  exact lower_15 (h 5 7 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem puncture (t : TopPair n a b) (target : d + 1 = gap n a b) :
    Design n d (stepBy (n-1) 1) := by
  intro p q _ _ hp pn hq qn lt
  apply crop (n := n) (Nat.coprime_one_right p) (Nat.coprime_one_right q)
    ((Nat.coprime_primes hp hq).mpr lt.ne) pn qn
  exact le_trans (by omega : d + (n-(n-1)) ≤ gap n a b) (t.lower hp hq pn qn lt.ne)

theorem least_puncture (t : TopPair n a b) (ha : 3 ≤ a) (target : d + 1 = gap n a b) :
    IsLeast {m | ∃ L : Fin m → ℕ, Design n d L} (n-1) := by
  refine ⟨⟨_,puncture t target⟩, ?_⟩
  rintro m ⟨L,h⟩
  letI : NeZero a := ⟨t.lp.ne_zero⟩
  letI : NeZero b := ⟨t.rp.ne_zero⟩
  have cut := h a b t.lp t.ln t.rp t.rn t.lt
  have z := near_full (r := n/(a*b)) cut ha (ha.trans t.lt.le) target
  rw [Nat.mul_div_cancel' (((Nat.coprime_primes t.lp t.rp).mpr t.lt.ne).mul_dvd_of_dvd_of_dvd
    t.ln t.rn)] at z
  omega

theorem least_seven : IsLeast {m | ∃ L : Fin m → ℕ, Design 210 1 L} 7 :=
  least_free triple_210

theorem least_209 : IsLeast {m | ∃ L : Fin m → ℕ, Design 210 59 L} 209 :=
  least_puncture top_210 (by decide) (by decide)

assert_kernel_only free
assert_kernel_only least_free
assert_kernel_only triple_210
assert_kernel_only fifteen
assert_kernel_only least_fifteen
assert_kernel_only puncture
assert_kernel_only least_puncture
assert_kernel_only least_seven
assert_kernel_only least_209
end Reading
end TetraStereo.Combinatorics.Universal.Recover
