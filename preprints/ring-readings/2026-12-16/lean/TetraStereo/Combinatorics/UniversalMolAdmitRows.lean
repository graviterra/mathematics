import TetraStereo.Combinatorics.UniversalMolAdmitShell
import TetraStereo.Combinatorics.UniversalMolFinishAdmission

/-!
# Quadratic validation of the complete written order

Each center scans the bond list a constant number of times. Only
bounded prefixes enter the final comparisons. The valence check runs
first, so truncation cannot hide either a missing or an invented ligand.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
open OneCenter HexagonCage.Runtime

variable (m : RawMolecule)

/-- All entries of the fixed allowed-valence table fit in one local test.
The sum of bond orders is shared by all alternatives in that test. -/
def usedM (i : ℕ) : Meter Bool :=
  (Finish.atomM m i).both (Meter.mk (m.incidentBondOrderSum i) (cells m.bonds fun _ => 1))
    fun a? total => match a? with
    | none => false
    | some a => a.allowedValences.any fun v => decide (a.explicitHydrogens + total ≤ v)

theorem usedM_out (i : ℕ) : (usedM m i).out = m.valenceOKAt? i := by
  cases h : m.atomAt? i <;>
    simp only [usedM,Finish.atomM,Meter.both,RawMolecule.valenceOKAt?,RawMolecule.usedValenceAt,h]

def indicesM : Meter (List ℕ) :=
  (Finish.countM m.atoms).next fun n => ⟨List.range n,loop n 1⟩

def valenceM := (indicesM m).next fun ids => forAll ids (usedM m)

theorem valenceM_out : (valenceM m).out = m.valenceOK? := by
  simp only [valenceM,indicesM,Finish.countM,Meter.next,forAll,usedM_out]
  rfl

def indicesCost (n : ℕ) := n+1 + loop n 1 + 1
def valenceCost (n : ℕ) := indicesCost n + loop n (n+1 + loop n 1 + 1) + 1

theorem valenceM_steps (n : ℕ) (ha : m.atoms.length ≤ n) (hb : m.bonds.length ≤ n) :
    (valenceM m).steps ≤ valenceCost n := by
  simp only [valenceM,indicesM,Finish.countM,Meter.next,forAll,valenceCost,indicesCost]
  refine Nat.add_le_add_right (Nat.add_le_add (by gcongr)
    (cells_le (List.length_range.le.trans ha) ?_)) _
  intro i _
  simp only [usedM,Meter.both,Finish.atomM,cells_const]
  have hi : min i m.atoms.length ≤ n := (min_le_right _ _).trans ha
  gcongr

/-- Stored order or the fallback from the reference parser. Either
choice is charged both the prefix lookup and a complete bond traversal. -/
def writtenM (i : ℕ) : Meter (List ℕ) :=
  ⟨m.writtenNeighbors i, i+1 + cells m.bonds (fun _ => 1) + 1⟩

def rowM (n i : ℕ) : Meter Bool :=
  (writtenM m i).both
    (Meter.mk (m.bonds.filterMap (other n i)) (cells m.bonds fun _ => 1))
      fun u v => matchSmall u (v.take 6)

theorem rowM_out (ok : m.ValenceOK) (i : Fin m.atomCount) :
    (rowM m m.atomCount i).out = matchSmall (m.writtenNeighbors i) (shell m i) := by
  change matchSmall (m.writtenNeighbors i) ((shell m i).take 6) = _
  rw [List.take_of_length_le (shell_length m ok i)]

def rowsM :=
  (Finish.countM m.atoms).next fun n =>
    (Meter.mk (List.range n) (loop n 1)).next fun ids => forAll ids (rowM m n)

theorem rowsM_iff (ok : m.ValenceOK) :
    (rowsM m).out = true ↔ m.WrittenNeighborExact := by
  rw [← exact_iff m ok]
  change (List.range m.atomCount).all (fun i => (rowM m m.atomCount i).out) = true ↔ _
  rw [List.all_eq_true]
  exact ⟨fun h i => (rowM_out m ok i).symm.trans (h _ (List.mem_range.mpr i.isLt)),
    fun h i hi => (rowM_out m ok ⟨i,List.mem_range.mp hi⟩).trans (h _)⟩

def rowsCost (n : ℕ) :=
  n+1 + (loop n 1 + loop n (n + loop n 1 + 1 + loop n 1 + 1) + 1) + 1

theorem rowsM_steps (n : ℕ) (ha : m.atoms.length ≤ n) (hb : m.bonds.length ≤ n) :
    (rowsM m).steps ≤ rowsCost n := by
  simp only [rowsM,Finish.countM,Meter.next,forAll,rowsCost]
  refine Nat.add_le_add_right (Nat.add_le_add (by omega) (Nat.add_le_add_right
    (Nat.add_le_add (by gcongr) (cells_le (List.length_range.le.trans ha) ?_)) _)) _
  intro i hi
  have h : i+1 ≤ n := (List.mem_range.mp hi).trans_le ha
  simp only [rowM,Meter.both,writtenM,cells_const]
  gcongr

def localM := (valenceM m).next fun yes => if yes then rowsM m else unitOp false

theorem localM_iff : (localM m).out = true ↔ m.ValenceOK ∧ m.WrittenNeighborExact := by
  simp only [localM,Meter.next,valenceM_out]
  split
  next h =>
    have ok := m.valenceOK?_eq_true_iff.mp h
    simp only [rowsM_iff m ok,ok,true_and]
  next h => simp [unitOp,mt m.valenceOK?_eq_true_iff.mpr h]

theorem localM_steps (n : ℕ) (ha : m.atoms.length ≤ n) (hb : m.bonds.length ≤ n) :
    (localM m).steps ≤ valenceCost n + rowsCost n + 1 := by
  simp only [localM,Meter.next]
  refine Nat.add_le_add_right (Nat.add_le_add (valenceM_steps m n ha hb) ?_) _
  split
  · exact rowsM_steps m n ha hb
  · simp [unitOp,rowsCost]

assert_kernel_only valenceM_out
assert_kernel_only valenceM_steps
assert_kernel_only rowsM_iff
assert_kernel_only rowsM_steps
assert_kernel_only localM_iff
assert_kernel_only localM_steps
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
