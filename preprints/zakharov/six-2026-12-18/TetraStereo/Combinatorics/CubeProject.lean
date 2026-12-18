import TetraStereo.Combinatorics.SpatProject
import TetraStereo.Combinatorics.CubeProfile

/-! All nineteen-label shadows of model 3 are listed. -/
namespace Zakharov.Family.Cube19
open Ten ModelFilter Face SpatialLift

def F : Evaluate := fun r p =>
  r.1 + (r.2.1-r.1)*(1-p 0) + (r.2.2.1-r.1)*(1-p 1) + (r.2.2.2-r.1)*(p 2-1)

def codes : List ℕ := [108871,466495,718171,1715855,3858755,3903775]

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

private theorem pass0 : checking model2 (weights[0]!) F codes = true := by decide +kernel
private theorem pass1 : checking model2 (weights[1]!) F codes = true := by decide +kernel
private theorem pass2 : checking model2 (weights[2]!) F codes = true := by decide +kernel
private theorem pass3 : checking model2 (weights[3]!) F codes = true := by decide +kernel
private theorem pass4 : checking model2 (weights[4]!) F codes = true := by decide +kernel
private theorem pass5 : checking model2 (weights[5]!) F codes = true := by decide +kernel
private theorem pass6 : checking model2 (weights[6]!) F codes = true := by decide +kernel
private theorem pass7 : checking model2 (weights[7]!) F codes = true := by decide +kernel
private theorem pass8 : checking model2 (weights[8]!) F codes = true := by decide +kernel
private theorem pass9 : checking model2 (weights[9]!) F codes = true := by decide +kernel
private theorem pass10 : checking model2 (weights[10]!) F codes = true := by decide +kernel
private theorem pass11 : checking model2 (weights[11]!) F codes = true := by decide +kernel
private theorem pass12 : checking model2 (weights[12]!) F codes = true := by decide +kernel
private theorem pass13 : checking model2 (weights[13]!) F codes = true := by decide +kernel

theorem checked : weights.all (fun x => checking model2 x F codes) = true := by
  simp only [weights,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13⟩

theorem listed : codes.all (fun c => inputs.flatten.contains c) = true := by
  decide +kernel

private theorem anchors {Y : Data} (h : hist Y model2 ∈ weights) :
    ∃ i j k l, Basis Y F i j k l := by
  have all : weights.all (fun x => decide (0 < (x[6]?).getD (0:ℤ) ∧ 0 < (x[2]?).getD (0:ℤ) ∧
      0 < (x[5]?).getD (0:ℤ) ∧ 0 < (x[7]?).getD (0:ℤ))) := by decide +kernel
  have hh := of_decide_eq_true (List.all_eq_true.mp all _ h)
  change 0 < population Y ![1,1,1] ∧ 0 < population Y ![0,1,1] ∧
    0 < population Y ![1,0,1] ∧ 0 < population Y ![1,1,2] at hh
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
  linear_combination n' - (Y n 0 + Y n 1 - Y n 2)*i'
    - (1 - Y n 0)*j' - (1 - Y n 1)*k' - (Y n 2 - 1)*l'

theorem model : LiftZ.CheckModel 19 model2 := by
  intro Y mem h Z a b c d hd ht hz hg hf bd _
  have wt : hist Y model2 ∈ weights := profiles mem h
  obtain ⟨i,j,k,l,bs⟩ := anchors wt
  exact verified mem (by decide +kernel) bs (List.all_eq_true.mp checked _ wt) listed
    hd ht hz hg hf bd

assert_kernel_only model
end Zakharov.Family.Cube19
