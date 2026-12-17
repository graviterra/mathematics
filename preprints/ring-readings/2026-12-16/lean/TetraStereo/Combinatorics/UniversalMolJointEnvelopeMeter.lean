import TetraStereo.Combinatorics.UniversalMolJointEnvelopeDiff
import TetraStereo.Combinatorics.UniversalMolJointJets

/-!
# Exact arithmetic RAM cost of generating all derivative probes

Charge each derivative and list cell, including the degree traversal
that decides the depth for each candidate. Sampling charges a fresh
degree traversal on each expression, generation of all integer indices,
pair construction, and both levels of list concatenation. Expressions
in the emitted pairs are shared by reference.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Work HexagonCage.Runtime

def towerM : ℕ → Plane → Meter (List Plane)
  | 0, _ => unitOp []
  | n+1, e => (diffAtM 1 e).next fun d => (towerM n d).localOp (e :: ·)

def towerCost : ℕ → Plane → ℕ
  | 0, _ => 1
  | n+1, e => diffAtCost 1 e + (towerCost n (diffAt 1 e) + 1) + 1

@[simp] theorem towerM_out (n : ℕ) (e : Plane) : (towerM n e).out = tower n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => simp only [towerM,Meter.next,Meter.localOp,diffAtM_out,ih,tower]

theorem towerM_steps (n : ℕ) (e : Plane) : (towerM n e).steps = towerCost n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp only [towerM,Meter.next,Meter.localOp,diffAtM_out,diffAtM_steps,ih,towerCost]

private def indicesM (k : ℕ) : ℕ → Meter (List ℕ)
  | 0 => unitOp []
  | n+1 => (indicesM (k+1) n).localOp (k :: ·)

private theorem indicesM_out (k n : ℕ) : (indicesM k n).out = List.range' k n := by
  induction n generalizing k <;> simp_all only [indicesM,unitOp,Meter.localOp,List.range']

private theorem indicesM_steps (k n : ℕ) : (indicesM k n).steps = n+1 := by
  induction n generalizing k <;> simp_all only [indicesM,unitOp,Meter.localOp]

def samplesM (e : Plane) : Meter (List Probe) :=
  (planeDegreeM e).next fun n => (indicesM 0 (n+1)).next fun xs =>
    emit xs fun i => unitOp (e,i)

def samplesCost (e : Plane) :=
  exprNodes e + (e.degree + 2 + loop (e.degree+1) 1 + 1) + 1

@[simp] theorem samplesM_out (e : Plane) : (samplesM e).out = samples e := by
  simp only [samplesM,Meter.next,emit,unitOp,planeDegreeM_out,indicesM_out,
    samples,List.range_eq_range']

theorem samplesM_steps (e : Plane) : (samplesM e).steps = samplesCost e := by
  simp only [samplesM,Meter.next,emit,unitOp,planeDegreeM_out,planeDegreeM_steps,
    indicesM_out,indicesM_steps,cells_const,List.length_range',samplesCost]

def branchM (e : Plane) : Meter (List Probe) :=
  (planeDegreeM e).next fun n => (towerM n e).next fun ts => concatMap ts samplesM

def branchCost (e : Plane) :=
  exprNodes e + (towerCost e.degree e +
    cells (tower e.degree e) (fun d => samplesCost d + (samples d).length) + 1) + 1

@[simp] theorem branchM_out (e : Plane) :
    (branchM e).out = (tower e.degree e).flatMap samples := by
  simp only [branchM,Meter.next,planeDegreeM_out,towerM_out,concatMap,samplesM_out]

theorem branchM_steps (e : Plane) : (branchM e).steps = branchCost e := by
  simp only [branchM,Meter.next,planeDegreeM_out,planeDegreeM_steps,towerM_out,
    towerM_steps,concatMap,samplesM_out,samplesM_steps,branchCost]

def probesM (f : Formula (Fin 2)) : Meter (List Probe) :=
  (candidatesM f).next fun xs => concatMap xs branchM

def probesCost (f : Formula (Fin 2)) :=
  candidatesCost f +
    cells (candidates f) (fun e => branchCost e + ((tower e.degree e).flatMap samples).length) + 1

@[simp] theorem probesM_out (f : Formula (Fin 2)) : (probesM f).out = probes f := by
  simp only [probesM,Meter.next,candidatesM_out,concatMap,branchM_out,probes]

theorem probesM_steps (f : Formula (Fin 2)) : (probesM f).steps = probesCost f := by
  simp only [probesM,Meter.next,candidatesM_out,candidatesM_steps,concatMap,branchM_out,
    branchM_steps,probesCost]

assert_kernel_only towerM_out
assert_kernel_only towerM_steps
assert_kernel_only samplesM_out
assert_kernel_only samplesM_steps
assert_kernel_only branchM_out
assert_kernel_only branchM_steps
assert_kernel_only probesM_out
assert_kernel_only probesM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
