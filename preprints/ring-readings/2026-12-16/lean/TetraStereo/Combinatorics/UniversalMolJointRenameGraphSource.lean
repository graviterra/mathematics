import TetraStereo.Combinatorics.UniversalMolJointRenameGraphMeter
import TetraStereo.Combinatorics.UniversalMolFinishBundle
import TetraStereo.Combinatorics.UniversalMolInput

/-!
# A constitutional relabelling policy on expanded molecular graphs

Use this policy after explicit hydrogen expansion. Color each vertex
by element, optional isotope mass number, charge and aromatic flag. The bond table
comes from the parser's resonance normalization, retaining aromatic
bonds and the localized order of other bonds. Written neighbor order,
source positions, directional markers and tetrahedral parity tokens
are excluded from these colors. They can still constrain which poses
are admitted. The equivalence compares two valid poses and does not
assert that every graph automorphism preserves validity.

Both color tables are materialized before the search. The meter charges
the atom prefix lookups, default bond normalization, and a complete
bond scan for each ordered pair.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open OneCenter HexagonCage.Runtime Lens.Intake.Finish

abbrev Color := Element × Option ℕ × Int × Bool

def atomColor (a : AtomSpec) : Color := (a.element,a.isotope?,a.charge,a.aromatic)

variable (m : RawMolecule)

def site (i : Fin m.atomCount) := (m.atomAt? i.val).map atomColor

def bond (i j : Fin m.atomCount) := (resonanceNormalize m).bondSemantics i.val j.val

def constitution : Scheme m.atomCount := graph (site m) (bond m)

theorem mem_constitution (g : Fin m.atomCount → Fin m.atomCount) :
    g ∈ (constitution m).moves ↔
      Function.Bijective g ∧ (∀ i, site m (g i) = site m i) ∧
        ∀ i j, bond m (g i) (g j) = bond m i j :=
  mem_graph (site m) (bond m) g

def sitesM : Meter (Fin m.atomCount → Option Color) :=
  cache fun i => (atomM m i.val).localOp (Option.map atomColor)

theorem sitesM_out : (sitesM m).out = site m := cache_out _

theorem sitesM_steps : (sitesM m).steps ≤ loop m.atomCount (m.atomCount+2) := by
  apply cells_le List.length_finRange.le
  intro i _
  exact Nat.add_le_add_right (Nat.add_le_add_right (min_le_right _ _) _) _

def edgeM (r : ResonanceNormalization) (i j : Fin m.atomCount) :=
  (first r.normalized.bonds fun b => unitOp (b.connects i.val j.val)).localOp fun (b? : Option RawBond) =>
    match b? with
    | none => none
    | some b => if b.kind = ParsedBondKind.aromatic then some NormalizedBondSemantics.aromaticDelocalized
      else some (NormalizedBondSemantics.localized b.kind.order)

theorem edgeM_out (i j : Fin m.atomCount) :
    (edgeM m (resonanceM m).out i j).out = bond m i j := by
  rfl

theorem edgeM_steps (i j : Fin m.atomCount) :
    (edgeM m (resonanceM m).out i j).steps = loop m.bonds.length 1 + 1 := by
  simp only [edgeM,resonanceM_out,resonanceNormalize,RawMolecule.normalizeUnspecifiedBonds,
    first,unitOp,Meter.localOp,cells_const,List.length_map]

def bondsM :=
  (resonanceM m).next fun r => cache fun i => cache fun j => edgeM m r i j

theorem bondsM_out : (bondsM m).out = bond m := by
  simp only [bondsM,Meter.next,cache_out,edgeM_out]

def bondsCost (n b : ℕ) :=
  2*(n+b)^2 + 6*(n+b) + 5 + loop n (loop n (loop b 1 + 1)) + 1

theorem bondsM_steps : (bondsM m).steps ≤ bondsCost m.atomCount m.bonds.length := by
  refine Nat.succ_le_succ (Nat.add_le_add (resonanceM_steps m _ (Nat.le_add_right _ _)
    (Nat.le_add_left _ _)) ?_)
  exact (cache_steps _ fun i => cache_steps _ fun j => edgeM_steps m i j).le

def constitutionM : Meter (Scheme m.atomCount) :=
  (countM m.atoms).next fun _ => (sitesM m).next fun v =>
    (bondsM m).next fun e => graphM v e

def constitutionCost (n b : ℕ) :=
  n+1 + (loop n (n+2) + (bondsCost n b + graphCost n + 1) + 1) + 1

theorem constitutionM_out : (constitutionM m).out = constitution m := by
  simp only [constitutionM,Meter.next,graphM_out,sitesM_out,bondsM_out,constitution]

theorem constitutionM_steps :
    (constitutionM m).steps ≤ constitutionCost m.atomCount m.bonds.length := by
  exact Nat.succ_le_succ (Nat.add_le_add le_rfl (Nat.succ_le_succ
    (Nat.add_le_add (sitesM_steps m) (Nat.succ_le_succ
      (Nat.add_le_add (bondsM_steps m) (graphM_steps _ _))))))

def symmetrySize (s : String) : Option ℕ :=
  match parseAndNormalizeOpenSMILESCertified s with
  | .error _ => none
  | .ok c => some (constitutionM (MolQuery.expanded c)).out.moves.length

#guard (graphM (id : Fin 0 → Fin 0) (fun _ _ => ())).out.moves.length == 1
#guard (graphM (fun _ : Fin 4 => ()) (fun i j => decide (i+1 = j))).out.moves.length == 4
#guard (graphM (id : Fin 4 → Fin 4) (fun _ _ => ())).out.moves.length == 1
#guard symmetrySize "P12P3P1P23" == some 24
#guard symmetrySize "S1SSS1" == some 8
#guard symmetrySize "[34S]1SSS1" == some 2
#guard symmetrySize "[34S]1[32S][34S][32S]1" == some 4
#guard symmetrySize "C1CC1" == some 48
#guard symmetrySize "[2H]C1CC1" == some 8
#guard symmetrySize "C1CC" == none

assert_kernel_only mem_constitution
assert_kernel_only sitesM_out
assert_kernel_only sitesM_steps
assert_kernel_only edgeM_out
assert_kernel_only edgeM_steps
assert_kernel_only bondsM_out
assert_kernel_only bondsM_steps
assert_kernel_only constitutionM_out
assert_kernel_only constitutionM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
