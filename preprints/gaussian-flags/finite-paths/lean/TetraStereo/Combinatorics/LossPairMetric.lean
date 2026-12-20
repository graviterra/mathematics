import TetraStereo.Combinatorics.LossPairStage

/-! # Exact entropy-weighted metric in one common digit chart

The limit comes from the ordinary sequence of finite costs. No further
subsequence, selector estimate or assumption about covariance is needed.
-/
namespace Graviterra.LossGrid.Code
open Radix FrameRoute Filter Topology Fintype GridMetric SignedSelection
noncomputable section
variable {S : Rules} (h : Output S) {A : Type} [Fintype A] [Nonempty A]
    {P Q : ℝ → Setoid A} (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "out" => Passage.universeOf h
local notation "G" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))

theorem shared_metric {m : ℕ} {d : Fin m → ℕ} (pos : ∀ i, 1 < d i)
    {x y : Fin m → ℝ} (ax : Antitone x) (ay : Antitone y)
    {e : A ≃ (∀ i, Fin (d i))} (rx : ChainFactor.Reads P x e) (ry : ChainFactor.Reads Q y e) :
    let B : Code P := ⟨m,d,pos,x,ax,e,rx⟩
    let C : Code Q := ⟨m,d,pos,y,ay,e,ry⟩
    sq (G) (B.value c h u) (C.value c h u) =
      ∑ i, rate (d i) * (x i - y i)^2 := by
  intro B C
  apply (out).ordinaryDistance (.read ((B.package c u).sample h (fun _ => 1)))
    (.read ((C.package c u).sample h (fun _ => 1)))
  apply (scores_limit c d pos x y).congr'
  exact Eventually.of_forall (fun k => (shared_stage h c u pos ax ay rx ry k).symm)

theorem energy (B : Code P) :
    sq (G) (B.value c h u) (origin (G)) = ∑ i, rate (B.d i) * B.t i ^ 2 := by
  have l := scores_limit c B.d B.pos B.t 0
  simp only [Pi.zero_apply, sub_zero] at l
  apply (B.package c u).energy h (fun _ => 1)
  apply l.congr'
  refine Eventually.of_forall fun k => ?_
  change _ = ∑ i : Fin (c.width k (card A)), (CubeAdapt.times (B.lift c k) i)^2
  rw [B.times_eq c k]
  have f := scores_cost c k (B.bits c k) (B.budget c k) B.t 0
  simp only [Pi.zero_apply, repeatLoss,envelope,zero_div,sub_zero,bits,
    digits,Fintype.card_fin] at f
  exact f.symm

theorem shared_pairing {m : ℕ} {d : Fin m → ℕ} (pos : ∀ i, 1 < d i)
    {x y : Fin m → ℝ} (ax : Antitone x) (ay : Antitone y)
    {e : A ≃ (∀ i, Fin (d i))} (rx : ChainFactor.Reads P x e) (ry : ChainFactor.Reads Q y e) :
    let B : Code P := ⟨m,d,pos,x,ax,e,rx⟩
    let C : Code Q := ⟨m,d,pos,y,ay,e,ry⟩
    cross (G) (B.value c h u) (C.value c h u) = ∑ i, rate (d i) * x i * y i := by
  intro B C
  have z := sq_expansion (G) (B.value c h u) (C.value c h u)
  rw [shared_metric h c u pos ax ay rx ry,energy h c u B,energy h c u C] at z
  have alg : (∑ i, rate (d i) * (x i - y i)^2) =
      (∑ i, rate (B.d i) * B.t i ^ 2) + (∑ i, rate (C.d i) * C.t i ^ 2) -
      2 * ∑ i, rate (d i) * x i * y i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [B,C]; ring
  linarith only [z,alg]

#print axioms shared_metric
#print axioms energy
#print axioms shared_pairing
end
end Graviterra.LossGrid.Code
