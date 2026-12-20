import TetraStereo.Combinatorics.LossPairLimit
import TetraStereo.Combinatorics.LossGridSample

/-! # The exact finite metric for two paths in a common digit ordering -/
namespace Graviterra.LossGrid
open Radix FrameRoute Filter Topology Fintype GridMetric SignedSelection BorrowedBit
noncomputable section
variable {S : Rules} (h : Output S)

theorem schedule_euclid {n : ℕ} (u : Fin n ↪ ℕ) (p : Equiv.Perm (Bits (Fin n)))
    (x y : Fin n → ℝ) :
    sq (realized S) (schedule h u p x) (schedule h u p y) = ∑ i, (x i - y i)^2 := by
  unfold schedule mixed relabel
  rw [GridMetric.sq,act_law]
  exact (standardFlat h u).euclid x y

namespace Code
variable {A : Type} [Fintype A] [Nonempty A] {P Q : ℝ → Setoid A}
    (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)

theorem shared_stage {m : ℕ} {d : Fin m → ℕ} (pos : ∀ i, 1 < d i)
    {x y : Fin m → ℝ} (ax : Antitone x) (ay : Antitone y)
    {e : A ≃ (∀ i, Fin (d i))} (rx : ChainFactor.Reads P x e) (ry : ChainFactor.Reads Q y e)
    (k : ℕ) :
    let B : Code P := ⟨m,d,pos,x,ax,e,rx⟩
    let C : Code Q := ⟨m,d,pos,y,ay,e,ry⟩
    sq (realized S) (((B.package c u).sample h (fun _ => 1)).atStage k)
      (((C.package c u).sample h (fun _ => 1)).atStage k) =
      ∑ i, ((c.width k (d i) : ℝ) / c.n k) * (x i - y i)^2 := by
  intro B C
  rw [B.exact_stage,C.exact_stage]
  have charts : C.chart c k = B.chart c k := rfl
  rw [charts,schedule_euclid]
  have z := scores_cost c k (B.bits c k) (B.budget c k) x y
  refine z.trans (Finset.sum_congr rfl (fun i _ => ?_))
  simp [bits,digits,B]

#print axioms shared_stage
end Code
#print axioms schedule_euclid
end
end Graviterra.LossGrid
