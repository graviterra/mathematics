import TetraStereo.Combinatorics.UniversalMolWorkExpandStep

/-!
# From a certified parsed molecule to the materialized graph

The arithmetic RAM starts with a successful normalization certificate.
It charges a single shared range for initializing and visiting all source
atoms. Each initial neighbour lookup includes the missing-row fallback.
Each nonempty hydrogen block pays for updating the three evolving lists.
On certified input the final neighbour repair is provably the identity,
so the measured implementation omits it. The equality is of full records,
including original provenance and ordered rows, not just of edge sets.

Counts exclude parsing and checking the supplied certificate, subsequent
policy and geometry work, and bit complexity. No coordinates, acyclicity
assumptions or bounds on the number or overlap of rings are required.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux
open OneCenter OneCenter.RawMolecule HexagonCage.Runtime
open MolQuery (Cert expanded)

namespace Hydrogen

private theorem six (a : AtomSpec) (v : ℕ) (h : v ∈ a.allowedValences) : v ≤ 6 := by
  cases e : a.element <;> cases ar : a.aromatic <;>
    simp [AtomSpec.allowedValences,e,ar,Element.allowedValences] at h <;> try omega
  split at h <;> simp at h <;> omega

theorem count_le (m : RawMolecule) (ok : m.ValenceOK) (i : ℕ) :
    m.hydrogenCountAt i ≤ 6 := by
  cases he : m.atomAt? i with
  | none => simp [hydrogenCountAt,he]
  | some a =>
    obtain ⟨v,h,b⟩ := incidentBondOrderSum_add_hydrogenCountAt_supported m ok i a he
    have := six a v h
    omega

private theorem growth (m : RawMolecule) (s : HydrogenExpansionState) (i : ℕ) :
    let t := withExplicitHydrogensStep m s i
    t.1.length = s.1.length + m.hydrogenCountAt i ∧
    t.2.1.length = s.2.1.length + m.hydrogenCountAt i := by
  simp only [withExplicitHydrogensStep]
  split
  · rename_i h
    simp [beq_iff_eq.mp h]
  simp only [List.length_append,List.length_replicate,
    (spliceHydrogenBondsWithPredecessor_perm _ _ _ _).length_eq,
    List.length_map,List.length_range,and_self]

private def sourceRowM (m : RawMolecule) (i : ℕ) :=
  (Meter.mk m.neighborOrder[i]? (i+1)).both
    (Meter.mk (m.bonds.filterMap fun b =>
      if b.source == i then some b.target
      else if b.target == i then some b.source
      else none) (cells m.bonds (fun _ => 1))) Option.getD

private theorem sourceRow_out (m : RawMolecule) (i : ℕ) :
    (sourceRowM m i).out = m.writtenNeighbors i := by
  simp only [sourceRowM,Meter.both,writtenNeighbors]
  cases m.neighborOrder[i]? <;> rfl

private def startM (m : RawMolecule) (is : List ℕ) :=
  (emit m.atoms fun a => unitOp (materializedAtomSpec a)).both
    (emit is (sourceRowM m)) fun atoms rows => (atoms,m.bonds,rows)

private theorem start_out (m : RawMolecule) :
    (startM m (List.range m.atomCount)).out = initialHydrogenExpansionState m := by
  simp only [startM,Meter.both,emit,sourceRow_out,unitOp,initialHydrogenExpansionState]

private theorem start_steps (m : RawMolecule) :
    (startM m (List.range m.atomCount)).steps ≤
      loop m.atomCount 1 + loop m.atomCount (m.atomCount + loop m.bonds.length 1 + 1) + 1 := by
  simp only [startM,Meter.both,emit,unitOp,cells_const]
  refine Nat.add_le_add_right (Nat.add_le_add le_rfl (cells_le (List.length_range.le) ?_)) _
  intro i hi
  have := List.mem_range.mp hi
  simp only [sourceRowM,Meter.both,cells_const]
  omega

private def walkM (m : RawMolecule) (s : HydrogenExpansionState) :
    List ℕ → Meter HydrogenExpansionState
  | [] => unitOp s
  | i :: is => (stepM m s i).next fun t => walkM m t is

private theorem walk_out (m : RawMolecule) (s : HydrogenExpansionState) (is : List ℕ) :
    (walkM m s is).out = is.foldl (withExplicitHydrogensStep m) s := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp only [walkM,Meter.next,step_out,ih,List.foldl_cons]

private theorem walk_bound (m : RawMolecule) (ok : m.ValenceOK)
    (s : HydrogenExpansionState) (is : List ℕ) (valid : ∀ i ∈ is, i < m.atomCount)
    (shape : s.ShapeInvariant m)
    (atoms : s.1.length + 6*is.length ≤ 7*m.atomCount)
    (bonds : s.2.1.length + 6*is.length ≤ m.bonds.length + 6*m.atomCount) :
    let w := walkM m s is
    w.steps ≤ loop is.length (67*m.atomCount + 11*m.bonds.length + 122) ∧
    w.out.1.length ≤ 7*m.atomCount ∧
    w.out.2.1.length ≤ m.bonds.length + 6*m.atomCount ∧
    w.out.1.length + s.2.1.length = s.1.length + w.out.2.1.length := by
  induction is generalizing s with
  | nil => exact ⟨by simp [walkM,unitOp,loop], by simpa [walkM,unitOp] using atoms,
      by simpa [walkM,unitOp] using bonds, rfl⟩
  | cons i is ih =>
    have hi := valid i (by simp)
    have hn := count_le m ok i
    have hg := growth m s i
    have full := shape.fullOrder
    simp only [List.length_cons] at atoms bonds
    have tail := ih _ (fun j hj => valid j (List.mem_cons_of_mem _ hj))
      (withExplicitHydrogensStep_preserves_shapeInvariant m s i shape) (by omega) (by omega)
    have one := step_steps m s i
    simp only [walkM,Meter.next,step_out,List.length_cons,loop,Nat.succ_mul] at *
    omega

def rawM (m : RawMolecule) :=
  (Meter.mk m.atomCount (m.atoms.length + 1)).next fun n =>
    (Meter.mk (List.range n) (loop n 1)).next fun is =>
      ((startM m is).next fun s => walkM m s is).localOp fun t =>
        { t.toRawMolecule with introductionPredecessors := m.introductionPredecessors }

theorem raw_out (m : RawMolecule) (ok : m.StereochemicalAdmissible) :
    (rawM m).out = m.withExplicitHydrogens := by
  simp only [rawM,Meter.next,Meter.localOp,start_out,walk_out,withExplicitHydrogens]
  rw [no_repair m ok _ (fun _ h => List.mem_range.mp h)]

end Hydrogen

/-- The certified query supplies a proof-erased precondition for avoiding row repair. -/
def expandM (c : Cert) : Meter RawMolecule := Hydrogen.rawM c.result.parsed

theorem expandM_out (c : Cert) : (expandM c).out = expanded c :=
  Hydrogen.raw_out _ c.stereochemicalAdmissible

def expandCost (n e : ℕ) :=
  n + 1 + (loop n 1 + ((loop n 1 + loop n (n + loop e 1 + 1) + 1 +
    loop n (67*n + 11*e + 122) + 1) + 1) + 1) + 1

open Hydrogen

private theorem expansion (c : Cert) :
    let m := c.result.parsed
    (expandM c).steps ≤ expandCost m.atomCount m.bonds.length ∧
    (expanded c).atomCount ≤ 7*m.atomCount ∧
    (expanded c).bonds.length ≤ m.bonds.length + 6*m.atomCount ∧
    (expanded c).atomCount + m.bonds.length = m.atomCount + (expanded c).bonds.length := by
  intro m
  have start := start_steps m
  have tail := walk_bound m c.valenceOK (initialHydrogenExpansionState m) (List.range m.atomCount)
    (fun _ h => List.mem_range.mp h) (initialHydrogenExpansionState_shapeInvariant m)
    (by simp [initialHydrogenExpansionState, atomCount]; omega)
    (by simp [initialHydrogenExpansionState])
  rw [← expandM_out]
  change (rawM m).steps ≤ _ ∧ (rawM m).out.atomCount ≤ _ ∧
    (rawM m).out.bonds.length ≤ _ ∧
    (rawM m).out.atomCount + _ = _ + (rawM m).out.bonds.length
  simp only [rawM,Meter.next,Meter.localOp,start_out,expandCost,
    HydrogenExpansionState.toRawMolecule]
  simp only [atomCount]
  simp only [List.length_range,initialHydrogenExpansionState,List.length_map,atomCount] at tail
  simp only [initialHydrogenExpansionState,atomCount]
  simp only [atomCount] at start
  omega

theorem expandM_steps (c : Cert) :
    (expandM c).steps ≤ expandCost c.result.parsed.atomCount c.result.parsed.bonds.length :=
  (expansion c).1

theorem expand_atoms (c : Cert) :
    (expanded c).atomCount ≤ 7*c.result.parsed.atomCount := (expansion c).2.1

theorem expand_bonds (c : Cert) :
    (expanded c).bonds.length ≤ c.result.parsed.bonds.length + 6*c.result.parsed.atomCount :=
  (expansion c).2.2.1

/-- Adding terminal hydrogens preserves the difference between bond and atom counts. -/
theorem expand_balance (c : Cert) :
    (expanded c).atomCount + c.result.parsed.bonds.length =
      c.result.parsed.atomCount + (expanded c).bonds.length := (expansion c).2.2.2

theorem expand_polynomial (n e : ℕ) :
    expandCost n e = 68*n^2 + 13*n*e + 131*n + 10 := by
  unfold expandCost loop
  ring

assert_kernel_only Hydrogen.count_le
assert_kernel_only Hydrogen.raw_out
assert_kernel_only expandM_out
assert_kernel_only expandM_steps
assert_kernel_only expand_atoms
assert_kernel_only expand_bonds
assert_kernel_only expand_balance
assert_kernel_only expand_polynomial

/-- The bond-order handshake counts every valid bond at both endpoints,
including bonds that close any number of cycles. -/
theorem incident_handshake (m : RawMolecule) (well : m.WellFormed) :
    ∑ i ∈ Finset.range m.atomCount, m.incidentBondOrderSum i =
      2 * (m.bonds.map (fun b => (b.kind.order : ℕ))).sum := by
  simp_rw [incidentBondOrderSum_eq_incidentContributionAt_sum]
  have sum (bs : List RawBond) (valid : ∀ b ∈ bs, m.BondEndpointsOK b) :
      (∑ i ∈ Finset.range m.atomCount, (bs.map (incidentContributionAt i)).sum) =
        2 * (bs.map (fun b => (b.kind.order : ℕ))).sum := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      obtain ⟨l,r,d⟩ := valid b (List.mem_cons_self ..)
      have one (i : ℕ) :
          incidentContributionAt i b = (if b.source = i then b.kind.order else 0) +
            (if b.target = i then b.kind.order else 0) := by
        by_cases h : b.source = i
        · subst i
          simp [incidentContributionAt,d.symm]
        simp [incidentContributionAt,h]
      simp only [List.map_cons,List.sum_cons,one,Finset.sum_add_distrib,
        ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))]
      simp [l,r,two_mul]
      ac_rfl
  exact sum m.bonds well

private theorem atom_budget (m : RawMolecule) (ok : m.ValenceOK) (i : ℕ) (hi : i < m.atomCount) :
    m.incidentBondOrderSum i + m.hydrogenCountAt i ≤ 6 := by
  obtain ⟨a,h⟩ := listGet?_exists_of_lt m.atoms i hi
  obtain ⟨v,hv,b⟩ := incidentBondOrderSum_add_hydrogenCountAt_supported m ok i a h
  exact b.trans (six a v hv)

theorem expand_valence (c : Cert) :
    let m := c.result.parsed
    2 * (m.bonds.map (fun b => (b.kind.order : ℕ))).sum + (expanded c).atomCount ≤
      7 * m.atomCount := by
  intro m
  have le : ∑ i ∈ Finset.range m.atomCount,
      (m.incidentBondOrderSum i + m.hydrogenCountAt i) ≤
      ∑ _ ∈ Finset.range m.atomCount, (6 : ℕ) := by
    apply Finset.sum_le_sum
    intro i hi
    exact atom_budget m c.valenceOK i (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib, incident_handshake m c.admissible.1,
    Finset.sum_const,Finset.card_range,smul_eq_mul] at le
  have count : (expanded c).atomCount =
      m.atomCount + ((List.range m.atomCount).map m.hydrogenCountAt).sum :=
    UniversalProof.Agent149.HydrogenWrittenNeighborRecovery.expansionPrefix_atomListLength m _
  have fin : (List.range m.atomCount).toFinset = Finset.range m.atomCount := by
    ext i
    simp
  rw [← List.sum_toFinset _ List.nodup_range,fin] at count
  change (expanded c).atomCount = m.atomCount + ∑ i ∈ Finset.range m.atomCount, m.hydrogenCountAt i at count
  omega

/-- Valence gives a quadratic bound in source atoms alone. -/
theorem expandM_quadratic (c : Cert) :
    let n := c.result.parsed.atomCount
    (expandM c).steps ≤ 107*n^2 + 131*n + 10 := by
  intro n
  have e := expand_valence c
  have lower (bs : List RawBond) : bs.length ≤ (bs.map (fun b => (b.kind.order : ℕ))).sum := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have pos : 0 < (b.kind.order : ℕ) := by cases b.kind <;> decide
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      rw [Nat.add_comm]
      exact Nat.add_le_add pos ih
  have count : n ≤ (expanded c).atomCount := by
    have h : (expanded c).atomCount = n +
        ((List.range n).map c.result.parsed.hydrogenCountAt).sum :=
      UniversalProof.Agent149.HydrogenWrittenNeighborRecovery.expansionPrefix_atomListLength _ _
    rw [h]; exact Nat.le_add_right _ _
  have size : c.result.parsed.bonds.length ≤ 3*n := by
    have h := lower c.result.parsed.bonds
    dsimp only [n] at *
    omega
  calc
    _ ≤ _ := expandM_steps c
    _ = 68*n^2 + 13*n*c.result.parsed.bonds.length + 131*n + 10 := expand_polynomial _ _
    _ ≤ 68*n^2 + 13*n*(3*n) + 131*n + 10 := by gcongr
    _ = _ := by ring

assert_kernel_only incident_handshake
assert_kernel_only expand_valence
assert_kernel_only expandM_quadratic

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux
