import TetraStereo.Combinatorics.GridLocated
import TetraStereo.Combinatorics.GridPathPairLimit

/-! # Equal-cell paths in a single signed rank table

The finite support and the concrete reading come from the path.
There is no chart, action, covariance or marginal hypothesis.
-/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedSelection Replication ProbabilityTheory
  CubeAdapt CubeChart
noncomputable section
variable {S : Rules} (h : Output S) {α β : Type} [Finite α] [Finite β]
    {n m : ℕ} (u : Fin n ↪ ℕ) (v : Fin m ↪ ℕ)
    (ref : α ≃ Word n) (alt : β ≃ Word m)
    {P Q : ℝ → Setoid α} {Y : ℝ → Setoid β}
local notation "G" => realized S

theorem path_eval (p : Path P) {e : α ≃ Word n} (r : Reads P e) :
    pathValue h u ref p =
      onCube h u (e.symm.trans ref) ((standardFlat h u).read (times P)) :=
  (family h u).eval calibrated_half ref p r

theorem path_distance (p : Path P) (q : Path Q)
    (c : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) :
    sq (G) (pathValue h u ref p) (pathValue h u ref q) =
      ∑ i : Fin n, (times P i - times Q i)^2 :=
  (family h u).euclidean calibrated_half ref p q c

theorem path_energy (p : Path P) :
    sq (G) (pathValue h u ref p) (origin (G)) = ∑ i : Fin n, (times P i)^2 := by
  obtain ⟨e,r,_⟩ := p.coordinates ((Nat.card_congr ref).trans (cardWord n))
  let E := (family h u).chartAt (e.symm.trans ref)
  have z : origin (G) = E.read 0 := E.zero.symm
  rw [z]
  unfold pathValue
  rw [(family h u).eval calibrated_half ref p r]
  simpa only [Pi.zero_apply,sub_zero] using E.euclid (times P) 0

theorem path_normal (p : Path P) :
    Normal (pathValue h u ref p) (∑ i : Fin n, (times P i)^2).toNNReal := by
  rw [← path_energy h u ref p]
  exact (path_located h u ref p).generated.normal

theorem path_pair (p : Path P) (y : Path Y) :
    IsGaussian (law (G) (pathValue h u ref p) (pathValue h v alt y)) :=
  generatedGaussian (path_located h u ref p).generated (path_located h v alt y).generated

theorem path_independent (p : Path P) (y : Path Y)
    (d : Disjoint (Finset.univ.map u) (Finset.univ.map v)) :
    law (G) (pathValue h u ref p) (pathValue h v alt y) =
      (gaussianReal 0 (∑ i : Fin n, (times P i)^2).toNNReal).prod
        (gaussianReal 0 (∑ j : Fin m, (times Y j)^2).toNNReal) :=
  disjointLaw h d (path_located h u ref p).based (path_located h v alt y).based
    (path_normal h u ref p) (path_normal h v alt y)

theorem path_action (p : Path P) (g : Equiv.Perm α) :
    pathValue h u ref (transport_path p g) =
      onCube h u (ref.symm.trans (g.trans ref)) (pathValue h u ref p) :=
  (family h u).relabel calibrated_half ref p g

theorem path_scale (p : Path P) {c : ℝ} (hc : 0 < c) :
    pathValue h u ref (affine_path p hc 0) = scale (G) c (pathValue h u ref p) :=
  (family h u).rescale calibrated_half ref p hc

theorem path_lift (p : Path P) (b : ℝ) :
    pathValue h u ref (affine_path p zero_lt_one b) =
      plus (G) ((standardFlat h u).read (fun _ => b)) (pathValue h u ref p) :=
  ((family h u).lift calibrated_half ref p b).trans (coneSum (G) _ _)

/-- The paths can lie in different charts. -/
theorem path_shift (p : Path P) (q : Path Q) (b : ℝ) :
    sq (G) (pathValue h u ref (affine_path p zero_lt_one b))
      (pathValue h u ref (affine_path q zero_lt_one b)) =
      sq (G) (pathValue h u ref p) (pathValue h u ref q) :=
  (family h u).shift_isometry calibrated_half ref p q b

#print axioms path_eval
#print axioms path_distance
#print axioms path_energy
#print axioms path_normal
#print axioms path_pair
#print axioms path_independent
#print axioms path_action
#print axioms path_scale
#print axioms path_lift
#print axioms path_shift
end
end Graviterra.GridMetric
