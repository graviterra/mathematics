import TetraStereo.Combinatorics.AlignRanks
import TetraStereo.Combinatorics.AlphabetPlacementTransfer
import TetraStereo.Combinatorics.PassageTable

/-! # Simultaneous rank transfer on a placed alphabet diagram

Each column chooses its own copy, observation type, loss path and
calendar. All columns over one source use the same system of readings.
Even the thresholds may vary with the approximation index.
-/
namespace Graviterra.AlphabetPlacement.Diagram
open Filter RankForcing RankForcing.Table SignedOrbit SignedSelection Alphabet GridMetric
open scoped Topology
noncomputable section
variable {Λ : Type} {n d : ℕ} {q : Fin d → ℕ} (D : Diagram q)
  {f : ∀ n, ∀ j : Index q, D.source n j.1 ≃ D.target n j}
  (P : ∀ n, Layout q (D.source n) (D.target n) (f n))
  {S : Rules} (M : ∀ n i, Readings (realized S) (Cube ((P n).src i)))
  (j : Λ → Index q) {X : Λ → Type}
  {v : ∀ i, ℝ → (D.toFormat (j i)).space → X i} {b : Λ → ℝ}
  (h : ∀ i, LossPath (v i) (b i))
  (s : ∀ i, Schedule (events (v i) (startTime (v i) (b i))))

def sourceFlags (k : ℕ) (i : Λ) : Flag (termRank S) :=
  D.leftFlag P (j i) (fun n => M n (j i).1) (h i).adjust (s i).form (2^k)

def placedFlags (k : ℕ) (i : Λ) : Flag (termRank S) :=
  D.rightFlag P (j i) (fun n => M n (j i).1) (h i).adjust (s i).form (2^k)

local notation "A" => D.sourceFlags P M j h s
local notation "B" => D.placedFlags P M j h s

variable (u : ∀ n, 0 < n → D.uniformError (P n))
include u

theorem columns (t : ℕ → Λ → ℝ) (i : Λ) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, cutGap (A k i) (B k i) (t k i) ≤ C * rate^k := by
  obtain ⟨C,g⟩ := D.allCuts P (j i) (fun n => M n (j i).1) u (h i) (s i)
  exact ⟨C,g.mono fun k p => p (t k i)⟩

theorem ranksClose (t : ℕ → Λ → ℝ) (a : Term Λ n) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      dist ((cutRules S (A k) (t k)).r a) ((cutRules S (B k) (t k)).r a) ≤ C * rate^k := by
  obtain ⟨C,p⟩ := cost_geometric (fun k i => cutGap (A k i) (B k i) (t k i)) a
    (onLeaves_of_all (D.columns P M j h s u t) a)
  exact ⟨C,p.mono fun k e => (cut_budget S (A k) (B k) (t k) a).trans e⟩

/-- No adjacent-stage compatibility is needed for equality of the two
passage ranks. Both sides use the same filter. -/
theorem sameRank (t : ℕ → Λ → ℝ) (a : Term Λ n) :
    (Passage.table (fun k => cutRules S (A k) (t k))).r a =
      (Passage.table (fun k => cutRules S (B k) (t k))).r a := by
  obtain ⟨C,p⟩ := D.ranksClose P M j h s u t a
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one rate_pos.le rate_lt).const_mul C
  rw [mul_zero] at l
  apply dist_eq_zero.mp
  exact le_antisymm (le_of_tendsto_of_tendsto
    ((Passage.rankLim (fun k => cutRules S (A k) (t k)) a).dist
      (Passage.rankLim (fun k => cutRules S (B k) (t k)) a))
    (l.mono_left Passage.refines) (p.filter_mono Passage.refines)) dist_nonneg

/-- Consecutive stage compatibility suffices for an ordinary limit and
a quantitative tail estimate against the resulting passage table. -/
theorem ordinaryRank (t : ℕ → Λ → ℝ) (a : Term Λ n) (R : ℕ → Term.Rules Λ Term.Valid)
    (matchRanks : ∀ᶠ k in atTop, (R k).r a = (cutRules S (A k) (t k)).r a ∧
      (R (k+1)).r a = (cutRules S (B k) (t k)).r a) :
    Tendsto (fun k => (R k).r a) atTop (𝓝 ((Passage.table R).r a)) ∧
      ∃ C : ℝ, ∀ᶠ k in atTop, dist ((R k).r a) ((Passage.table R).r a) ≤
        C * rate^k / (1-rate) := by
  obtain ⟨C,p⟩ := D.ranksClose P M j h s u t a
  have e : ∀ᶠ k in atTop, dist ((R k).r a) ((R (k+1)).r a) ≤ C * rate^k := by
    filter_upwards [matchRanks,p] with k hk pk
    rwa [hk.1,hk.2]
  obtain ⟨r,l,bound⟩ := geometric_tail (fun k => (R k).r a) C e
  rw [Passage.ordinary R a l]
  exact ⟨l,C,bound⟩

#print axioms columns
#print axioms ranksClose
#print axioms sameRank
#print axioms ordinaryRank
end
end Graviterra.AlphabetPlacement.Diagram
