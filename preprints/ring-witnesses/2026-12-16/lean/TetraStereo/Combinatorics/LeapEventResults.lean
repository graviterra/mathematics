import TetraStereo.Combinatorics.LeapEventPrimes
import TetraStereo.Combinatorics.LeapEventLimit

/-!
# Eventual exact law for any finite family of at least three prime periods

The minimum uses fixed readings of unknown nonconstant binary words.
A large enough ring admits distinct sites with precisely those period
candidates. The ring size may grow with the required distance.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual

open Finset Sparse

open Filter Topology

noncomputable def cost (P : Finset ℕ) := minimum (base P)

theorem finite_law (P : Finset ℕ) (pr : ∀ r ∈ P, Nat.Prime r) (count : 3 ≤ P.card) :
    ∃ p ∈ P, ∃ q ∈ P,
      3 ≤ p ∧ p < q ∧ (∀ r ∈ P, r ≠ q → r ≤ p) ∧
      (∀ d, IsLeast {m | Realized P d m} (cost P d)) ∧
      (∀ d N, Supported P N → cost P d * base P ≤ N →
        IsLeast {m | OnRing N d m} (cost P d)) ∧
      (∃ D, ∀ d ≥ D, cost P (d+(p+q-2)) = cost P d + p*q) ∧
      Tendsto (fun d : ℕ => (cost P d : ℝ) / (d : ℝ)) atTop
        (𝓝 (((p*q : ℕ) : ℝ) / ((p+q-2 : ℕ) : ℝ))) := by
  obtain ⟨p,pm,q,qm,hp,top⟩ := two_largest pr count
  obtain ⟨hn,supp⟩ := supported_base pr
  refine ⟨p,pm,q,qm,hp,top.lt,?_,?_,?_,recurrence hn top hp,ratio_limit hn top hp⟩
  · intro r hr ne
    exact top.maximal r (pr r hr) ((supp r (pr r hr)).mp hr) ne
  · intro d
    simp only [realized_iff pr]
    exact least_distinct hn top hp d
  intro d N same room
  exact least_on_ring hn top hp ((same_iff pr).mp same) room

assert_kernel_only lower
assert_kernel_only strict_gap
assert_kernel_only block
assert_kernel_only least
assert_kernel_only long_step
assert_kernel_only recurrence
assert_kernel_only ratio_limit
assert_kernel_only least_distinct
assert_kernel_only least_on_ring
assert_kernel_only finite_law

end TetraStereo.Combinatorics.Universal.Recover.Reading.Eventual
