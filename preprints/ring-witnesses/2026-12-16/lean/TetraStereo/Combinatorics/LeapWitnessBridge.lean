import TetraStereo.Combinatorics.LeapClockResults
import TetraStereo.Combinatorics.LeapCostProduct
import TetraStereo.Combinatorics.LeapCodeResults
import TetraStereo.Combinatorics.LeapBoolResults

/-!
# Connecting the arithmetic results to paths on a spatial ring

Prime addresses count distinguished reference poses. They do not count all
points or path components in the continuous space of placements.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
open Nat Finset

namespace Paired
variable {b d n : ℕ}

/-- Each hit really realizes every input-selected shift on the same pose. -/
theorem hits_iff [NeZero n] (hn : 3 ≤ n) (k : Label b → ℕ) (x : Word b) {p : ℕ} :
    p ∈ hits n k x ↔ p ∈ n.primeFactors ∧ pose p 1 ∈ admissible n ∧
      ∀ i, LeapCode.response n p (k (i,x i)) := by
  rw [hits,mem_filter]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,(LeapCode.pose_bit hn hp 0).1,
      fun i => (LeapCode.pose_bit hn hp _).2.mpr (h i)⟩
  · rintro ⟨hp,_,h⟩
    exact ⟨hp,fun i => (LeapCode.pose_bit hn hp _).2.mp (h i)⟩

def Physical (b n : ℕ) : Prop :=
  3 ≤ n ∧ ∀ A : Word b → Prop, ∃ k : Label b → ℕ, Legal n k ∧
    ∀ x, A x ↔ realizes n (admissible n) (Set.range fun i => k (i,x i))

theorem joint (hn : 3 ≤ n) (k : Label b → ℕ) (x : Word b) :
    realizes n (admissible n) (Set.range fun i => k (i,x i)) ↔
      (hits n k x).Nonempty := by
  letI : NeZero n := ⟨by omega⟩
  rw [exact_criterion hn,Prime.not_coprime_iff_dvd]
  simp only [hits, Finset.Nonempty,mem_filter,mem_primeFactors,dvd_setGcd_iff,
    Set.forall_mem_range,and_assoc]
  exact exists_congr fun _ => ⟨fun ⟨a,c,e⟩ => ⟨a,c,NeZero.ne n,e⟩,
    fun ⟨a,c,_,e⟩ => ⟨a,c,e⟩⟩

theorem physical_iff : Physical b n ↔ Boolean b n := by
  by_cases h : 3 ≤ n
  · simp only [Physical,Boolean,joint h,gcd_nonempty (show 0 < n by omega)]
  · simp [Physical,Boolean,h]

theorem minimum_geometry (hb : 0 < b) :
    IsLeast {n | Physical b n} (minimum b 1) := by
  simp only [physical_iff]
  exact least_boolean hb

end Paired

open Filter Set Real
open scoped Topology
open TetraStereo.Combinatorics.Universal.Erasure
noncomputable section

variable {S : Set ℕ} {q : ℕ → ℕ} (inc : StrictMono q)
    (enum : Set.range q = {i : ℕ | i.Prime ∧ i ∈ S})
    {M A : ℝ → ℝ} (law : Law (completeScore M) A)

private theorem all_primes : Set.range (nth Nat.Prime) = {i : ℕ | i.Prime} := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact nth_mem_of_infinite infinite_setOf_prime j
  · intro h
    exact ⟨_,nth_count h⟩

include inc enum law in
/-- Compare genuine geometric minima with a difference of observed thresholds.
The sole asymptotic expansion input is the one for the complete score. -/
theorem geometric_erasures {C D : ℕ → ℕ}
    (c : ∀ m, 2 ≤ m → IsLeast {n | Eligible Set.univ m n} (C m))
    (d : ∀ m, 2 ≤ m → IsLeast {n | Eligible S m n} (D m))
    {a δ : ℝ} (hd : 0 < δ)
    (sep : ∀ᶠ L in atTop, A L + a ∈ Icc δ (1-δ))
    (ref : ∀ᶠ L in atTop, A L ∈ Icc (0:ℝ) 1) :
    Tendsto (fun L => threshold S M L - threshold ∅ M L) atTop (𝓝 a) ↔
    Tendsto (fun m : ℕ => (1/2:ℝ) * ((C m : ℝ) / √(D m : ℝ)) ^ (1 / (m:ℝ))) atTop (𝓝 a) := by
  have h : ∀ᶠ m in atTop, C m = firstProduct m := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact (c m hm).unique (unrestricted_cost hm)
  have k : ∀ᶠ m in atTop, D m = prefixProduct q m := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact (d m hm).unique (minimum_cost inc enum hm)
  exact observed_witness_limit (nth_strictMono infinite_setOf_prime) all_primes h
    inc enum k law hd sep ref

end
assert_kernel_only Paired.hits_iff
assert_kernel_only Paired.physical_iff
assert_kernel_only Paired.minimum_geometry
assert_kernel_only geometric_erasures
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve
