import TetraStereo.Combinatorics.SpatTwelveVerify
import TetraStereo.Combinatorics.SpatTwelveVerify1
import TetraStereo.Combinatorics.SpatTwelveVerify2
import TetraStereo.Combinatorics.SpatTwelveVerify3
import TetraStereo.Combinatorics.SpatTwelveVerify4
import TetraStereo.Combinatorics.SpatTwelveVerify5
import TetraStereo.Combinatorics.SpatTwelveCount

/-! Nineteen-label shadows of model 12. -/
namespace Zakharov.Family.SpatialLift.Twelve
open Ten ModelFilter Face

theorem checked : listA.all fast = true := by
  simp only [listA,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19,pass20,pass21,pass22,pass23,pass24,pass25,pass26,pass27⟩

private theorem anchors {Y : Data} (h : Source (hist Y model11)) :
    ∃ i j k l, Basis Y F i j k l := by
  obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := h
  have hh : 0 < ((hist Y model11)[2]?).getD (0:ℤ) ∧ 0 < ((hist Y model11)[4]?).getD (0:ℤ) ∧
      0 < ((hist Y model11)[6]?).getD (0:ℤ) ∧ 0 < ((hist Y model11)[10]?).getD (0:ℤ) := by
    rw [eq]
    change (0:ℤ) < 2 ∧ (0:ℤ) < 2 ∧ (0:ℤ) < 2 ∧ (0:ℤ) < 2
    decide
  change 0 < population Y ![0,0,2] ∧ 0 < population Y ![0,1,1] ∧
    0 < population Y ![0,3,0] ∧ 0 < population Y ![1,1,1] at hh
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
  linear_combination n' - (1 + Y n 1 + 2*(Y n 2-2))*i'
    - (-Y n 0 - 2*Y n 1 - 3*(Y n 2-2))*j' - (Y n 1+Y n 2-2)*k' - Y n 0*l'

theorem model : LiftZ.CheckModel 19 model11 := by
  intro Y mem h Z a b c d hd ht hz hg hf bd _
  have wt := source mem h
  obtain ⟨i,j,k,l,bs⟩ := anchors wt
  apply verified mem (by decide +kernel) bs _ listed hd ht hz hg hf bd
  obtain ⟨p,hp,r,hr,pair,q,hq,triple,eq⟩ := wt
  rw [eq]
  exact fast_sound (List.all_eq_true.mp checked p hp) hr hq pair triple

assert_kernel_only model
end Zakharov.Family.SpatialLift.Twelve
