import TetraStereo.Combinatorics.UniversalMolJointSheetsDecode
import TetraStereo.Combinatorics.UniversalMolJointJetsMeter
import TetraStereo.Combinatorics.UniversalMolJointMergeMeter

/-!
# Arithmetic RAM cost of a common slope decoder

One cut polynomial serves all the sheets. Each jet needs two reciprocals.
Reuse the reciprocal of the vertical derivative in both the test and the
slope term. Expression constructors take references. Subsequent traversals
still charge every occurrence.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Cell Universal.Work HexagonCage.Runtime

def carrierM (f : Graph) (k : ℕ) : Meter RootCode :=
  ((atIndexM f k).next cutCoeffsM).localOp fun q => (q,0)

def carrierCost (f : Graph) (k : ℕ) :=
  atIndexCost f k + cutCoeffsCost (atIndex f k) + 1 + 1

@[simp] theorem carrierM_out (f : Graph) (k : ℕ) : (carrierM f k).out = carrier f k := by
  simp only [carrierM,Meter.localOp,Meter.next,atIndexM_out,cutCoeffsM_out,carrier]

theorem carrierM_steps (f : Graph) (k : ℕ) : (carrierM f k).steps = carrierCost f k := by
  simp only [carrierM,Meter.localOp,Meter.next,atIndexM_steps,atIndexM_out,cutCoeffsM_steps,
    carrierCost]

variable (c : RootCode) (k : ℕ)

def gateInvM (a d : Scalar) : Meter (Scalar × Scalar) :=
  (inverseM c a).both (inverseM c d) fun r s => ((1 - a*r) * (d*s),s)

def gateInvCost (a d : Scalar) := inverseCost c a + inverseCost c d + 1

@[simp] theorem gateInvM_out (a d : Scalar) :
    (gateInvM c a d).out = (gate c a d,inverse c d) := by
  simp only [gateInvM,Meter.both,inverseM_out,gate]

theorem gateInvM_steps (a d : Scalar) :
    (gateInvM c a d).steps = gateInvCost c a d := by
  simp only [gateInvM,Meter.both,inverseM_steps,gateInvCost]

private def branchM (e : Plane) : Meter (Scalar × Scalar) :=
  (freezeM k e).next fun a => (partialM 1 (e,k)).next (gateInvM c a)

private def branchCost (e : Plane) :=
  freezeCost k e + (partialCost 1 (e,k) +
    gateInvCost c (freeze k e) (freeze k (diffAt 1 e)) + 1) + 1

private theorem branchM_out (e : Plane) :
    (branchM c k e).out =
      (gate c (freeze k e) (freeze k (diffAt 1 e)),inverse c (freeze k (diffAt 1 e))) := by
  simp only [branchM,partialM,Meter.next,diffAtM_out,freezeM_out,gateInvM_out]

private theorem branchM_steps (e : Plane) : (branchM c k e).steps = branchCost c k e := by
  simp only [branchM,partialM,Meter.next,diffAtM_out,diffAtM_steps,freezeM_out,freezeM_steps,
    gateInvM_steps,branchCost,partialCost]

def ratioM : List Plane → Meter Scalar
  | [] => unitOp 0
  | e::es =>
    ((branchM c k e).both (partialM 0 (e,k)) fun gs b =>
      (gs.1 * (-b * gs.2),1 - gs.1)).both (ratioM es) fun uv tail => uv.1 + uv.2 * tail

def ratioCost : List Plane → ℕ
  | [] => 1
  | e::es => branchCost c k e + partialCost 0 (e,k) + 1 + ratioCost es + 1

@[simp] theorem ratioM_out (es : List Plane) : (ratioM c k es).out = ratio c k es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [ratioM,Meter.both,branchM_out,partialM,Meter.next,diffAtM_out,freezeM_out,
      ih,ratio]

theorem ratioM_steps (es : List Plane) : (ratioM c k es).steps = ratioCost c k es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [ratioM,Meter.both,branchM_steps,partialM,Meter.next,diffAtM_out,diffAtM_steps,
      freezeM_steps,ih,ratioCost,partialCost]

def slopeM (f : Graph) (i : ℕ) : Meter Scalar :=
  (carrierM f i).next fun r => (jetsM f).next (ratioM r i)

def slopeCost (f : Graph) (i : ℕ) :=
  carrierCost f i + (jetsCost f + ratioCost (carrier f i) i (jets f) + 1) + 1

@[simp] theorem slopeM_out (f : Graph) (i : ℕ) : (slopeM f i).out = slope f i := by
  simp only [slopeM,Meter.next,carrierM_out,jetsM_out,ratioM_out,slope]

theorem slopeM_steps (f : Graph) (i : ℕ) : (slopeM f i).steps = slopeCost f i := by
  simp only [slopeM,Meter.next,carrierM_out,carrierM_steps,jetsM_out,jetsM_steps,
    ratioM_steps,slopeCost]

assert_kernel_only carrierM_out
assert_kernel_only carrierM_steps
assert_kernel_only gateInvM_out
assert_kernel_only gateInvM_steps
assert_kernel_only ratioM_out
assert_kernel_only ratioM_steps
assert_kernel_only slopeM_out
assert_kernel_only slopeM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
