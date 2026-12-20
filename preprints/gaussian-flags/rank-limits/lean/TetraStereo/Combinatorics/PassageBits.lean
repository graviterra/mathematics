import TetraStereo.Combinatorics.PassageLocal
import TetraStereo.Combinatorics.GridUniformPaths

/-! # Changing binary alphabets as actual points

The dimension, the placement, the entire path and its jump calendar
can vary with the approximation index. The only size bound is on the
sum of squares of the loss times.
-/
namespace Graviterra.Passage
open Filter Topology MeasureTheory ProbabilityTheory RankForcing RankForcing.Table
  GridMetric Replication
open scoped NNReal
noncomputable section

variable {S : SignedSelection.Rules} {h : SignedSelection.Output S}
local notation "E" => realized S
local notation "X" => universeOf h
local notation "G" => realized (Series.target (Family.series (universeOf h)))
local notation "readout" => Series.reading (Family.series (universeOf h))

open CubeAdapt
namespace Bits
variable {n : ℕ → ℕ} (u : ∀ k, Fin (n k) ↪ ℕ)

structure Schedule (n : ℕ → ℕ) where
  path : ∀ k, ℝ → Setoid (Word (n k))
  valid : ∀ k, CubeAdapt.Path (path k)
  bound : ∃ C : ℝ, ∀ᶠ k in along, (∑ i : Fin (n k), (times (path k) i)^2) ≤ C

def sample (h : SignedSelection.Output S) (a : Schedule n) : Sample h where
  atStage k := pathValue h (u k) (Equiv.refl _) (a.valid k)
  member k := (path_located h (u k) (Equiv.refl _) (a.valid k)).generated.mem_hull
  bounded := by
    obtain ⟨C,m⟩ := a.bound
    refine ⟨Real.sqrt C,m.mono fun k e => ?_⟩
    unfold radius
    rw [path_energy]
    exact Real.sqrt_le_sqrt e

theorem energy_limit (a : Schedule n) :
    Tendsto (fun k => ∑ i : Fin (n k), (times (a.path k) i)^2) along
      (𝓝 (sq (G) (readout (sample u h a)) (origin (G)))) := by
  have e := (X).distance (.read (sample u h a)) .zero
  apply e.congr'
  exact Eventually.of_forall fun k => path_energy h (u k) (Equiv.refl _) (a.valid k)

theorem distance_limit (a b : Schedule n)
    (m : ∀ᶠ k in along, ∀ r s, a.path k r ≤ b.path k s ∨ b.path k s ≤ a.path k r) :
    Tendsto (fun k => ∑ i : Fin (n k), (times (a.path k) i - times (b.path k) i)^2) along
      (𝓝 (sq (G) (readout (sample u h a)) (readout (sample u h b)))) := by
  apply ((X).distance (.read (sample u h a)) (.read (sample u h b))).congr'
  exact m.mono fun k e => path_distance h (u k) (Equiv.refl _) (a.valid k) (b.valid k) e

theorem local_sample (h : SignedSelection.Output S) (p : Finset ℕ → ℕ → Finset ℕ) (b : Finset ℕ)
    (e : ∀ᶠ k in along, p b k = Finset.univ.map (u k)) (a : Schedule n) :
    Sample.near p b (sample u h a) := by
  apply (Sample.near_iff _ _ _).mpr
  refine ⟨sample u h a,?_,rfl⟩
  filter_upwards [e] with k d
  rw [d]
  exact (path_located h (u k) (Equiv.refl _) (a.valid k)).based

#print axioms sample
#print axioms energy_limit
#print axioms distance_limit
#print axioms local_sample
end Bits
end
end Graviterra.Passage
