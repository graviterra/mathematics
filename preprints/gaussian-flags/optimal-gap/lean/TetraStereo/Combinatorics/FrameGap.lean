import TetraStereo.Combinatorics.RationalFlags
import TetraStereo.Combinatorics.SpectatorBins

/-! The positive elementary mean on the seven-point plane. -/
namespace Graviterra.SignedFrames
open Module SignedRank Spectator FanoGap
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def point : Fin 7 → ℕ := ![1,2,4,3,6,7,5]
def functional : Fin 7 → ℕ := ![4,1,3,7,6,5,2]
def binaryDot (u v : ℕ) :=
  let w := u &&& v
  (w % 2 + (w/2) % 2 + (w/4) % 2) % 2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem frameMasks :
    ∀ i : Fin 7, ∀ j : Fin 3, ∀ r : Fin 4,
      let a := point (fst i j)
      let b := point (snd i j)
      let c := point (outside i r)
      let u := functional i
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ binaryDot u a = 0 ∧ binaryDot u b = 0 ∧
      binaryDot u (a ^^^ b) = 0 ∧ binaryDot u c = 1 ∧
      (a ^^^ b) = point (![i,i+1,i+3] j) := by decide

variable (d : Diagram V)
def elementaryMean : ℝ := (∑ r : Fin 4, averageCost (fun i => d.T i r))/4

theorem elementary_eq (wp : ∀ i j k, 0 < (d.W i j).w k)
    (tp : ∀ i r j k, 0 < (d.T i r j).w k) :
    elementaryMean d = averageCost d.W := by
  have h (i r j k) : dist2 (d.T i r j) (d.T i r k) = dist2 (d.W i j) (d.W i k) := by
    let f := d.frame i r j
    let g := d.frame i r k
    exact cancelSeparate f.hw f.ht g.hw g.ht (wp i j) (tp i r j) (wp i k) (tp i r k)
      (sameBin f.hs f.hu g.hs g.hu)
  have e (r : Fin 4) : averageCost (fun i => d.T i r) = averageCost d.W := by
    simp only [averageCost, h]
  unfold elementaryMean
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem elementaryGap [Nontrivial V] (wp : ∀ i j k, 0 < (d.W i j).w k)
    (tp : ∀ i r j k, 0 < (d.T i r j).w k) :
    3/140 < elementaryMean d := by
  rw [elementary_eq d wp tp]
  exact pairGap d

#print axioms frameMasks
#print axioms elementary_eq
#print axioms elementaryGap
end
end Graviterra.SignedFrames
