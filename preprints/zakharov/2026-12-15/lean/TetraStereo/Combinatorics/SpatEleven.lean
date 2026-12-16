import TetraStereo.Combinatorics.SpatProject
import TetraStereo.Combinatorics.SpatElevenCount

/-! All nineteen-label shadows of model 11 are listed. -/
namespace Zakharov.Family.SpatialLift.Eleven
open Ten ModelFilter Face

def F : Evaluate := fun r p =>
  r.1 + (r.2.1-r.1)*(p 0-1) + (r.2.2.1-r.1)*p 1 + (r.2.2.2-r.1)*(p 2-1)

def codes : List ℕ := [171547,201547,826607,856607,3999447,4372235,4528435,4780687,
  5044387,5654675,5810875,5825627]

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

theorem checked : weights.all (fun x => checking model10 x F codes) = true := by
  decide +kernel

theorem listed : codes.all (fun c => inputs.flatten.contains c) = true := by
  decide +kernel

private theorem anchors {Y : Data} (h : hist Y model10 ∈ weights) :
    ∃ i j k l, Basis Y F i j k l := by
  have all : weights.all (fun x => decide (0 < (x[2]?).getD (0:ℤ) ∧ 0 < (x[8]?).getD (0:ℤ) ∧
      0 < (x[5]?).getD (0:ℤ) ∧ 0 < (x[3]?).getD (0:ℤ))) := by decide +kernel
  have hh := of_decide_eq_true (List.all_eq_true.mp all _ h)
  change 0 < population Y ![1,0,1] ∧ 0 < population Y ![2,0,1] ∧
    0 < population Y ![1,1,1] ∧ 0 < population Y ![1,0,2] at hh
  obtain ⟨i,hi⟩ := hit hh.1
  obtain ⟨j,hj⟩ := hit hh.2.1
  obtain ⟨k,hk⟩ := hit hh.2.2.1
  obtain ⟨l,hl⟩ := hit hh.2.2.2
  refine ⟨i,j,k,l,fun R gen n => ?_⟩
  obtain ⟨m,c,hm,a,ha⟩ := gen
  have i' := ha i trivial
  have j' := ha j trivial
  have k' := ha k trivial
  have l' := ha l trivial
  have n' := ha n trivial
  rw [Fin.sum_univ_three] at n'
  simp [hi,hj,hk,hl,Fin.sum_univ_three] at i' j' k' l'
  apply mul_left_cancel₀ hm
  unfold F values
  dsimp only
  linear_combination n' - (3 - Y n 0 - Y n 1 - Y n 2)*i'
    - (Y n 0 - 1)*j' - (Y n 1)*k' - (Y n 2 - 1)*l'

theorem model : LiftZ.CheckModel 19 model10 := by
  intro Y mem h Z a b c d hd ht hz hg hf bd _
  have wt : hist Y model10 ∈ weights := profiles mem h
  obtain ⟨i,j,k,l,bs⟩ := anchors wt
  exact verified mem (by decide +kernel) bs (List.all_eq_true.mp checked _ wt) listed
    hd ht hz hg hf bd

assert_kernel_only model
end Zakharov.Family.SpatialLift.Eleven
