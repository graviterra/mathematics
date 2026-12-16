import TetraStereo.Combinatorics.LeapBoolLarge
import TetraStereo.Combinatorics.LeapBoolSmall
import TetraStereo.Combinatorics.LeapBoolRank

/-! # Exact fixed-modulus classification for paired rotations -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired

open Finset Nat

variable {b n d : ℕ}

def threshold (b d n : ℕ) : Prop :=
  if b = 1 then oneBound d n else
  if b = 2 ∧ d = 1 then cornerBound n else 2^(b-1)*d ≤ n.primeFactors.card

noncomputable def minimum (b d : ℕ) : ℕ :=
  if b = 1 then 3 * firstProduct d else
  if b = 2 ∧ d = 1 then 12 else firstProduct (2^(b-1)*d)

/-- Outputs use prime divisors of the gcd, counted without multiplicity. -/
theorem gcd_hits (hn : 0 < n) (k : Label b → ℕ) (x : Word b) :
    hits n k x = (Nat.gcd n (univ.gcd (fun i => k (i,x i)))).primeFactors := by
  have pos := Nat.gcd_pos_of_pos_left (univ.gcd (fun i => k (i,x i))) hn
  ext p
  simp [hits,Nat.mem_primeFactors,hn.ne',pos.ne',Nat.dvd_gcd_iff,
    Finset.dvd_gcd_iff,and_assoc]

theorem gcd_nonempty (hn : 0 < n) (k : Label b → ℕ) (x : Word b) :
    (hits n k x).Nonempty ↔ ¬ n.Coprime (univ.gcd (fun i => k (i,x i))) := by
  rw [Nat.Prime.not_coprime_iff_dvd]
  simp [Finset.Nonempty,hits,Nat.mem_primeFactors,hn.ne',Finset.dvd_gcd_iff,and_assoc]

theorem exact_iff (hb : 0 < b) (hd : 0 < d) :
    Exact b d n ↔ threshold b d n := by
  by_cases a : b = 1
  · subst b
    simpa [threshold] using one_iff (n := n) hd
  by_cases c : b = 2
  · subst b
    by_cases e : d = 1
    · subst d
      simpa [threshold] using corner_iff (n := n)
    simpa [threshold,e] using two_iff (n := n) (show 2 ≤ d by omega)
  simpa [threshold,a,c] using large_iff (n := n) (show 3 ≤ b by omega) hd

theorem robust_iff (hb : 0 < b) (hd : 0 < d) :
    Robust b d n ↔ threshold b d n := by
  by_cases a : b = 1
  · subst b
    simpa [threshold] using robust_one_iff (n := n) hd
  by_cases c : b = 2
  · subst b
    by_cases e : d = 1
    · subst d
      simpa [threshold] using robust_corner_iff (n := n)
    simpa [threshold,e] using robust_two_iff (n := n) (show 2 ≤ d by omega)
  simpa [threshold,a,c] using robust_large_iff (n := n) (show 3 ≤ b by omega) hd

theorem least_exact (hb : 0 < b) (hd : 0 < d) :
    IsLeast {n | Exact b d n} (minimum b d) := by
  by_cases a : b = 1
  · subst b
    simpa [minimum] using least_one hd
  by_cases c : b = 2
  · subst b
    by_cases e : d = 1
    · subst d
      simpa [minimum] using least_corner
    simpa [minimum,e] using least_two_deep (show 2 ≤ d by omega)
  simpa [minimum,a,c] using least_large (show 3 ≤ b by omega) hd

theorem least_robust (hb : 0 < b) (hd : 0 < d) :
    IsLeast {n | Robust b d n} (minimum b d) := by
  simp only [robust_iff hb hd,← exact_iff hb hd]
  exact least_exact hb hd

def Boolean (b n : ℕ) : Prop :=
  3 ≤ n ∧ ∀ A : Word b → Prop, ∃ k : Label b → ℕ, Legal n k ∧
    ∀ x, A x ↔ ¬ n.Coprime (univ.gcd (fun i => k (i,x i)))

theorem boolean_iff : Boolean b n ↔ Robust b 1 n := by
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn,fun A => ?_⟩
    obtain ⟨k,ok,e⟩ := h A
    refine ⟨k,ok,fun x => ?_⟩
    have a := (e x).trans (gcd_nonempty (by omega : 0 < n) k x).symm
    exact ⟨fun h => one_le_card.mpr (a.mp h),
      fun no => not_nonempty_iff_eq_empty.mp (mt a.mpr no)⟩
  rintro ⟨hn,h⟩
  refine ⟨hn,fun A => ?_⟩
  obtain ⟨k,ok,e⟩ := h A
  refine ⟨k,ok,fun x => ?_⟩
  rw [← gcd_nonempty (by omega : 0 < n)]
  refine ⟨fun a => one_le_card.mp ((e x).1 a),fun non => ?_⟩
  by_contra no
  rw [(e x).2 no] at non
  exact not_nonempty_empty non

theorem least_boolean (hb : 0 < b) :
    IsLeast {n | Boolean b n} (minimum b 1) := by
  simp only [boolean_iff]
  exact least_robust hb (by decide)

assert_kernel_only gcd_hits
assert_kernel_only gcd_nonempty
assert_kernel_only exact_iff
assert_kernel_only robust_iff
assert_kernel_only least_exact
assert_kernel_only least_robust
assert_kernel_only boolean_iff
assert_kernel_only least_boolean
assert_kernel_only extremizers
assert_kernel_only exact_extremizers
assert_kernel_only robust_extremizers

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.Paired
