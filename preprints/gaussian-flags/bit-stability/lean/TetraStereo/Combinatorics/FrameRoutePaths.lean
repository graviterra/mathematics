import TetraStereo.Combinatorics.FrameRouteUniform
import TetraStereo.Combinatorics.GridUniformPaths

/-! # Passing actual finite paths through two routings

Each stage of the sample is the grid reading of the transported path,
including a fixed local support. No common adapting chart is assumed.
-/
namespace Graviterra.FrameRoute
open Filter Topology Fintype GridMetric SignedSelection RankForcing
  RankForcing.Table Replication CubeAdapt CubeChart
noncomputable section
variable {S : Rules} (h : Output S)
local notation "readout" => Passage.Series.reading (Passage.Family.series (Passage.universeOf h))

theorem path_schedule {α : Type} [Finite α] {n : ℕ}
    (u : Fin n ↪ ℕ) (ref : α ≃ Word n)
    {P : ℝ → Setoid α} (p : Path P) {e : α ≃ Word n} (r : CubeAdapt.Reads P e)
    (g : Equiv.Perm α) :
    schedule h u (routed ref (e.symm.trans ref) g) (times P) =
      pathValue h u ref (transport_path p g) := by
  rw [chart_eq,path_action h u ref p g,path_eval h u ref p r]
  exact onCube_mul h u (ref.symm.trans (g.trans ref)).bijective
    (e.symm.trans ref).bijective _

structure Paths (A : ℕ → Type) (m : ℕ → ℕ) where
  ref : ∀ k, A k ≃ Word (m k)
  P : ∀ k, ℝ → Setoid (A k)
  path : ∀ k, Path (P k)
  rows : Rows (fun k => Fin (m k))
  weights : ∀ k, rows.x k = times (P k)

namespace Paths
variable {A : ℕ → Type} [∀ k, Fintype (A k)] {m : ℕ → ℕ} (B : Paths A m)

def coords (k : ℕ) := (B.path k).coordinates
  ((Nat.card_congr (B.ref k)).trans (cardWord (m k))) |>.choose

def base (k : ℕ) := (B.coords k).symm.trans (B.ref k)

def sample (g : ∀ k, Equiv.Perm (A k)) : Passage.Sample h :=
  B.rows.sample h (fun k => routed (B.ref k) (B.base k) (g k))

theorem exact_stage (g : ∀ k, Equiv.Perm (A k)) (k : ℕ) :
    (B.sample h g).atStage k =
      pathValue h (B.rows.u k) (B.ref k) (transport_path (B.path k) (g k)) := by
  change schedule h (B.rows.u k) (routed (B.ref k) (B.base k) (g k)) (B.rows.x k) = _
  rw [B.weights]
  exact path_schedule h _ _ (B.path k) ((B.path k).coordinates
    ((Nat.card_congr (B.ref k)).trans (cardWord (m k)))).choose_spec.1 _

theorem located (g : ∀ k, Equiv.Perm (A k)) (k : ℕ) :
    Located h (Finset.univ.map (B.rows.u k)) ((B.sample h g).atStage k) := by
  rw [B.exact_stage]
  exact path_located _ _ _ _

theorem same (r : FairBridge.Sparse h) (K : ∀ k, Finset (A k))
    (dense : Tendsto (fun k => ((K k).card : ℝ) / card (A k)) atTop (𝓝 1))
    (f g : ∀ k, Equiv.Perm (A k)) (agree : ∀ k a, a ∈ K k → f k a = g k a) :
    readout (B.sample h f) = readout (B.sample h g) :=
  B.rows.equal h r K dense B.ref B.base f g agree

#print axioms path_schedule
#print axioms exact_stage
#print axioms located
#print axioms same
end Paths
end
end Graviterra.FrameRoute
