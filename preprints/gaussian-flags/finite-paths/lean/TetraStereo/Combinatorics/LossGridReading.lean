import TetraStereo.Combinatorics.LossGridIntrinsic
import TetraStereo.Combinatorics.LossPairSeparation
import TetraStereo.Combinatorics.LossAddIntrinsic
import TetraStereo.Combinatorics.LossAddScale

/-! # A single reading for every finite equal-cell path

Only the path, the clock, the table and the placement enter the result.
The digit chart in the metric calculation can be chosen after the fact.
-/
namespace Graviterra.LossGrid
open CubeAdapt Fintype
open scoped Classical
noncomputable section
open Radix FrameRoute Filter Topology
variable {A : Type} [Fintype A] {P : ℝ → Setoid A}
open GridMetric RankForcing RankForcing.Table SignedSelection Replication
variable {S : Rules} (h : Output S)
  [Nonempty A] {Q R : ℝ → Setoid A} (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "G" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))

def sample (p : Path P) := ((Classical.choice (exists_code p)).package c u).sample h (fun _ => 1)

def reading (p : Path P) := readout (sample h c u p)

lemma via (p : Path P) (B : Code P) : reading h c u p = B.value c h u :=
  Code.intrinsic (Classical.choice (exists_code p)) c h u B

theorem energy (p : Path P) (B : Code P) :
    sq (G) (reading h c u p) (origin (G)) = ∑ i, rate (B.d i) * B.t i ^ 2 := by
  rw [via h c u p B, Code.energy]

theorem distance (p : Path P) (q : Path Q)
    {m : ℕ} {d : Fin m → ℕ} (pos : ∀ i, 1 < d i)
    {x y : Fin m → ℝ} (ax : Antitone x) (ay : Antitone y)
    {e : A ≃ (∀ i, Fin (d i))} (rx : ChainFactor.Reads P x e) (ry : ChainFactor.Reads Q y e) :
    sq (G) (reading h c u p) (reading h c u q) =
      ∑ i, rate (d i) * (x i - y i)^2 := by
  exact Code.distance_in h c u (Classical.choice (exists_code p))
    (Classical.choice (exists_code q)) pos ax ay rx ry

theorem pair (p : Path P) (q : Path Q)
    (comparable : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (e : A ≃ (∀ i, Fin (d i))) (x y : Fin m → ℝ),
      (∀ i, 1 < d i) ∧ Antitone x ∧ Antitone y ∧ ChainFactor.Reads P x e ∧
      ChainFactor.Reads Q y e ∧
      sq (G) (reading h c u p) (reading h c u q) = ∑ i, rate (d i) * (x i - y i)^2 ∧
      cross (G) (reading h c u p) (reading h c u q) = ∑ i, rate (d i) * x i * y i := by
  obtain ⟨m,d,e,x,y,a,b,f,r,s,_⟩ := ChainFactor.common p q comparable
  refine ⟨m,d,e,x,y,a,b,f,r,s,distance h c u p q a b f r s,?_⟩
  exact Code.pairing_in h c u (Classical.choice (exists_code p))
    (Classical.choice (exists_code q)) a b f r s

theorem separates (p : Path P) (q : Path Q)
    (comparable : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) :
    reading h c u p = reading h c u q ↔ P = Q :=
  Code.separates h c u (Classical.choice (exists_code p))
    (Classical.choice (exists_code q)) comparable

theorem addition (p : Path P) (q : Path Q)
    (comparable : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) (w : ChainFactor.SumLaw P Q R) :
    reading h c u w.1 = plus (G) (reading h c u p) (reading h c u q) := by
  exact Code.intrinsic_add c h u (Classical.choice (exists_code p))
    (Classical.choice (exists_code q)) (Classical.choice (exists_code w.1)) comparable w.2

#print axioms separates
#print axioms via
#print axioms energy
#print axioms distance
#print axioms pair
#print axioms addition
end
end Graviterra.LossGrid
