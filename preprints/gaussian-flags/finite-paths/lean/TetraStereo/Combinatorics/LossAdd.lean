import TetraStereo.Combinatorics.LossGridSample
import TetraStereo.Combinatorics.FairBridgeAction

/-! # Grid addition for comonotone signed losses

One numbering works for all three paths, including any tied losses. The
stage identity is exact before passage to the simultaneous reading.
-/
namespace Graviterra.LossGrid
open Radix FrameRoute Fintype GridMetric SignedSelection Filter Topology
  RankForcing RankForcing.Table Replication
noncomputable section
variable {A : Type} [Fintype A] [Nonempty A] {P Q R : ℝ → Setoid A}
  {S : Rules} (c : Clock) (h : Output S) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "target" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))

theorem Code.add_of_scores (X : Code P) (Y : Code Q) (Z : Code R)
    (first : ∀ k, Z.chart c k = X.chart c k)
    (second : ∀ k, Z.chart c k = Y.chart c k)
    (sum : ∀ k, Z.scores c k = X.scores c k + Y.scores c k) :
    Z.value c h u = plus (target) (X.value c h u) (Y.value c h u) := by
  let a := (X.package c u).sample h (fun _ => 1)
  let b := (Y.package c u).sample h (fun _ => 1)
  let z := (Z.package c u).sample h (fun _ => 1)
  apply ((Passage.universeOf h).identity (.read z) (.add (.read a) (.read b))).mpr
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun k => ?_
  change 0 = sq (realized S) (z.atStage k) (plus (realized S) (a.atStage k) (b.atStage k))
  unfold z a b
  rw [Z.exact_stage,X.exact_stage,Y.exact_stage,← first k,← second k,sum k,
    FairBridge.schedule_add,sq_same]

theorem value_add {m : ℕ} {d : Fin m → ℕ} (pos : ∀ i, 1 < d i)
    {x y : Fin m → ℝ} (ax : Antitone x) (ay : Antitone y) (az : Antitone (x+y))
    {e : A ≃ (∀ i, Fin (d i))} (rx : ChainFactor.Reads P x e)
    (ry : ChainFactor.Reads Q y e) (rz : ChainFactor.Reads R (x+y) e) :
    Code.value (P := R) ⟨m,d,pos,x+y,az,e,rz⟩ c h u =
      plus (target) (Code.value (P := P) ⟨m,d,pos,x,ax,e,rx⟩ c h u)
        (Code.value (P := Q) ⟨m,d,pos,y,ay,e,ry⟩ c h u) := by
  refine Code.add_of_scores c h u (P := P) (Q := Q) (R := R)
    ⟨m,d,pos,x,ax,e,rx⟩ ⟨m,d,pos,y,ay,e,ry⟩ ⟨m,d,pos,x+y,az,e,rz⟩
    (fun _ => rfl) (fun _ => rfl) ?_
  intro k
  funext j
  exact add_div _ _ _

#print axioms Code.add_of_scores
#print axioms value_add
end
end Graviterra.LossGrid
