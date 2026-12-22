import TetraStereo.Gaussian.Infinite

/-! Along a long run the discarded prefix can cost at most its
length times one marginal. In an upward crossing only one new cut
can increase the rank, since the threshold moves upwards. -/
noncomputable section
open Filter Topology Real
namespace Gaussian.Fragment
open Tail Asymptotic
variable {L : Type*} [Lattice L] [OrderBot L] (D : Fragment L)

def mix (b : ℕ → Bool) (i : ℕ) := if b i then D.bit i else D.A i

theorem mix_unit (b : ℕ → Bool) (i : ℕ) (a : ℝ) : D.d (D.mix b i a) = upper a := by
  unfold mix
  split
  · exact D.bitLaw i a
  · exact (D.law i).unit a

theorem mix_pair (b : ℕ → Bool) {i j : ℕ} (ne : i ≠ j) (a c : ℝ) :
    D.d (D.mix b i a ⊓ D.mix b j c) = upper a * upper c := by
  unfold mix
  split <;> split
  · exact D.pair_bit ne a c
  · rw [inf_comm,D.cross,mul_comm]
  · exact D.cross i j a c
  · exact D.pair_A ne a c

theorem cost (F G : ℕ → ℝ → L) {n m : ℕ} (a : ℝ)
    (unit : ∀ i, D.d (F i a) = upper a)
    (run : ∀ i, m ≤ i → i < n → F i = G i) :
    D.d (span F n a) ≤ D.d (span G n a) + (m:ℝ) * upper a := by
  have sub : span F n a ≤ span G n a ⊔ span F m a := by
    apply Finset.sup_le
    intro i hi
    rcases lt_or_ge i m with h|h
    · exact le_sup_of_le_right (Finset.le_sup (f := fun j => F j a) (Finset.mem_range.mpr h))
    · rw [run i h (Finset.mem_range.mp hi)]
      exact le_sup_of_le_left (Finset.le_sup (f := fun j => G j a) hi)
  linarith only [D.mono sub, D.modular (span G n a) (span F m a),
    D.nonneg (span G n a ⊓ span F m a), D.span_le F a _ (fun i => (unit i).le) m]

theorem jump (F : ℕ → ℝ → L) (anti : ∀ i, Antitone (F i))
    (unit : ∀ i a, D.d (F i a) = upper a) {α : ℝ} (ha : 1 < α) (n : ℕ) :
    D.d (span F (n+1) (level α (n+1))) ≤ D.d (span F n (level α n)) + upper (level α n) := by
  have h : level α n ≤ level α (n+1) := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ α by linarith)
    apply sqrt_le_sqrt
    by_cases z : n = 0
    · simp [z]
    · exact log_le_log (by positivity) (by simp)
  have sub : span F (n+1) (level α (n+1)) ≤ span F (n+1) (level α n) := by
    apply Finset.sup_le
    exact fun i hi => (anti i h).trans (Finset.le_sup (f := fun j => F j (level α n)) hi)
  have m := D.mono sub
  have eq : span F (n+1) (level α n) = F n (level α n) ⊔ span F n (level α n) := by
    simp only [span, Finset.range_add_one, Finset.sup_insert]
  rw [eq] at m
  linarith only [m,unit n (level α n),D.modular (F n (level α n)) (span F n (level α n)),
    D.nonneg (F n (level α n) ⊓ span F n (level α n))]
#print axioms mix_unit
#print axioms mix_pair
#print axioms cost
#print axioms jump
end Gaussian.Fragment
