import TetraStereo.Gaussian.ScalarNegativeFork
import TetraStereo.Gaussian.ScalarNegativeHistories
import TetraStereo.Gaussian.ScalarRealEnvelope
import Mathlib.Algebra.BigOperators.Fin

/-!
# Graviterra — four observations on the five-copy diagram

Each of the last three copies must accommodate the histories of the
first two in addition to its own. Independence of the three types of
history and the rank of a single copy bound the entire unary optimum.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "W" => V Five u hu
local notation "S" => model Five u hu
local notation "B" => broadcast (I := Five) u hu
local notation "X" => candidate u hu
abbrev Times := Index 3 Unit

variable {P : Set (Times → V Five u hu)}
local notation "L" => list X P

def effect {V : Type} [AddCommGroup V] (i : Five) (x : V) :=
  if i = 0 then x else if i = 1 then x+x else 0

theorem step {i : Five} {w} (h : w ∈ diagonal L i) (t : Fin 3) :
    w (t.succ,()) = effect i (w (t.castSucc,())) := by
  obtain ⟨v,hv,rfl⟩ := h
  have e : v (t.succ,()) = X (v (t.castSucc,())) := (res_zero _ _ _ _).mp hv.2 (t,())
  change B i (v (t.succ,())) = effect i (B i (v (t.castSucc,())))
  rw [e,effect]
  split
  · subst i
    exact first_value u hu _
  split
  · subst i
    exact second_value u hu _
  exact other_value u hu (by assumption) (by assumption) _

theorem force {i : Five} {w} (h : w ∈ diagonal L i) (e : w (0,()) = 0) : w = 0 := by
  funext ⟨t,⟨⟩⟩
  induction t using Fin.induction with
  | zero => exact e
  | succ j ih =>
    change w (j.succ,()) = 0
    rw [step u hu h j,ih]
    simp [effect]

theorem capacity (hp : Named P) (i : Five) : rank (diagonal L i) ≤ 1 / 5 := by
  have h := diagonal_named (labeled (candidate_graph u hu) hp) i
  have e : rank (diagonal L i) = rank (select ScalarIteration.first '' diagonal L i) :=
    select_rank (ranks S) h ScalarIteration.first fun _ hw z => force u hu hw (congrFun z ())
  let A := (univ : Set (Unit → W))
  have a : (ambient S).alg.has A := (ambient S).alg.full
  have d := diagonal_rank a (fun _ _ _ => mem_univ _) i
  have f : rank A = (Fintype.card Unit : ℝ) := (ranks S).whole
  have g : rank (diagonal A i) = 1/5 := by
    change (Fintype.card Five : ℝ) * rank (diagonal A i) = rank A at d
    rw [f] at d
    norm_num [Five] at d
    linarith only [d]
  rw [e,← g]
  apply mono (ranks S) (image_has (select_has (ambient S).alg _) h) (diagonal_named a i)
  rintro _ ⟨_,⟨v,_,rfl⟩,rfl⟩
  exact ⟨select ScalarIteration.first v,mem_univ _,rfl⟩

variable [Module ℚ (V Five u hu)]

theorem load (hp : (tests u hu).completed.has P) {i : Five} (a : i ≠ 0) (b : i ≠ 1) :
    rank (diagonal L 0) + rank (diagonal L 1) + rank (diagonal L i) ≤ rank (diagonal P i) := by
  have p := (tests u hu).inside hp
  have h := labeled (candidate_graph u hu) p
  have inc (j : Five) : diagonal L j ⊆ diagonal P j := image_mono fun _ hx => hx.1
  refine three (diagonal_named p i) (diagonal_named h 0) (diagonal_named h 1)
    (diagonal_named h i) ((inc 0).trans (transfer u hu a b hp))
    ((inc 1).trans (transfer u hu a b hp)) (inc i) (1,()) (2,()) ?_ ?_ ?_
  · intro w hw
    refine ⟨step u hu hw 1,fun e => force u hu hw ?_⟩
    exact (step u hu hw 0).symm.trans e
  · intro w hw
    refine ⟨step u hu hw 1,fun e => force u hu hw ?_⟩
    apply (smul_right_injective W (show (2 : ℚ) ≠ 0 by norm_num))
    exact (two_smul ℚ (w (0,()))).trans (((step u hu hw 0).symm.trans e).trans
      (smul_zero (2:ℚ)).symm)
  intro w hw
  have t (j : Fin 3) : w (j.succ,()) = 0 := by
    rw [step u hu hw j,effect,if_neg a,if_neg b]
  exact ⟨t 1,t 0⟩

theorem pressure (hp : (tests u hu).completed.has P) :
    4 * rank L - rank P ≤ 9/5 := by
  have p := (tests u hu).inside hp
  have h := labeled (candidate_graph u hu) p
  have k : Masked L := fun s _ hv =>
    move_kernel prev next (masked u hu hp s) (candidate_mask u hu s) hv
  have inc (i : Five) : rank (diagonal L i) ≤ rank (diagonal P i) :=
    mono (ranks S) (diagonal_named h i) (diagonal_named p i) (image_mono fun _ hx => hx.1)
  rw [components h k,components p (masked u hu hp),Fin.sum_univ_five,Fin.sum_univ_five]
  linarith only [inc 0,inc 1,load u hu hp (i := 2) (by decide) (by decide),
    load u hu hp (i := 3) (by decide) (by decide),load u hu hp (i := 4) (by decide) (by decide),
    capacity u hu p 2,capacity u hu p 3,capacity u hu p 4]

theorem ceiling : History.curve (tests u hu).completed X 4 ≤ 9/5 := by
  rw [show (4 : ℝ) = (↑(2:ℕ) : ℝ) + 1 + 1 by norm_num]
  apply (History.upper_iff (tests u hu).inside (tests u hu).closed (candidate_graph u hu)
    (candidate_keeps u hu) (n := 2) (t := 1) (by exact ⟨zero_le_one,le_rfl⟩)).mpr
  intro P hp
  norm_num [profit,charge,blend]
  exact sub_le_iff_le_add.mp (pressure u hu hp)

#print axioms step
#print axioms force
#print axioms capacity
#print axioms load
#print axioms pressure
#print axioms ceiling

end Graviterra.Gaussian.Cycle.Fork
end
