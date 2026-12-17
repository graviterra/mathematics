import TetraStereo.OneCenter.ProductionCIPRule1aGraphRealization
import TetraStereo.Combinatorics.HexagonRuntimeMeter
import Mathlib.Data.List.Perm.Subperm

/-!
# Bounded neighborhoods from the encoded valence law

A center has at most six incident records after valence admission.
This stays true even before bond uniqueness has been established.
A seventh written ligand therefore suffices to reject an invalid row.
No bound on the length of a ring or the number of overlapping rings is used.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
open OneCenter HexagonCage.Runtime

def other (n i : ℕ) (b : RawBond) : Option ℕ :=
  let keep (j : ℕ) := if j < n ∧ i ≠ j then some j else none
  if b.source == i then keep b.target else if b.target == i then keep b.source else none

theorem other_iff (n i j : ℕ) (b : RawBond) :
    other n i b = some j ↔ j < n ∧ i ≠ j ∧ b.connects i j = true := by
  simp only [other,RawBond.connects,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  split_ifs <;> grind

def shell (m : RawMolecule) (i : ℕ) := m.bonds.filterMap (other m.atomCount i)

theorem mem_shell (m : RawMolecule) (i j : ℕ) :
    j ∈ shell m i ↔ j < m.atomCount ∧ 0 < m.bondOrder i j := by
  rw [shell,List.mem_filterMap]
  by_cases eq : i = j
  · subst i
    simp [other_iff,m.bondOrder_self]
  rw [m.bondOrder_pos_iff_exists_bond eq]
  simp only [other_iff,eq,ne_eq,not_false_eq_true,true_and]
  grind

private theorem incident (n i a : ℕ) (bs : List RawBond) :
    a + (bs.filterMap (other n i)).length ≤ bs.foldl
      (fun t b => if b.source == i || b.target == i then t + b.kind.order else t) a := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,List.filterMap_cons]
    refine le_trans ?_ (ih _)
    have pos : 0 < b.kind.order := by cases b.kind <;> decide
    cases e : other n i b with
    | none => simp only; split <;> omega
    | some j =>
      have h := ((other_iff n i j b).mp e).2.2
      simp only [RawBond.connects,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
      have hi : (b.source == i || b.target == i) = true := by
        simp only [Bool.or_eq_true,beq_iff_eq]
        tauto
      simp only [hi,if_true,List.length_cons]
      rw [← Nat.add_assoc,add_right_comm]
      exact Nat.add_le_add_right (Nat.add_le_add_left pos a) _

private theorem max_allowed (a : AtomSpec) (v : ℕ) (h : v ∈ a.allowedValences) : v ≤ 6 := by
  cases e : a.element <;> cases ar : a.aromatic <;>
    simp [AtomSpec.allowedValences,e,ar,Element.allowedValences] at h <;> try omega
  split at h <;> simp at h <;> omega

theorem shell_length (m : RawMolecule) (h : m.ValenceOK) (i : Fin m.atomCount) :
    (shell m i).length ≤ 6 := by
  obtain ⟨a,ha⟩ := listGet?_exists_of_lt m.atoms i.val i.isLt
  change m.atomAt? i = some a at ha
  obtain ⟨v,hv,le⟩ := h i a ha
  have cap := max_allowed a v hv
  simp only [RawMolecule.usedValenceAt,ha] at le
  have cost : 0 + (shell m i).length ≤ m.incidentBondOrderSum i :=
    incident m.atomCount i 0 m.bonds
  omega

/-- A seven-cell lookahead also handles adversarially long stored orders. -/
def matchSmall (u v : List ℕ) : Bool :=
  let w := u.take 7
  decide (w.length ≤ 6) && decide w.Nodup &&
    w.all (fun j => decide (j ∈ v)) && v.all (fun j => decide (j ∈ w))

theorem matchSmall_iff (u v : List ℕ) (h : v.length ≤ 6) :
    matchSmall u v = true ↔ u.Nodup ∧ (∀ j, j ∈ u ↔ j ∈ v) := by
  simp only [matchSmall,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨le,nd⟩,a⟩,b⟩
    rw [List.length_take] at le
    have e : u.take 7 = u := List.take_of_length_le (by omega)
    rw [e] at nd a b
    exact ⟨nd,fun j => ⟨a j,b j⟩⟩
  · rintro ⟨nd,eq⟩
    have sub : u ⊆ v := fun {j} hj => (eq j).mp hj
    have le := (nd.subperm sub).length_le.trans h
    rw [List.take_of_length_le (by omega : u.length ≤ 7)]
    exact ⟨⟨⟨le,nd⟩,fun j => (eq j).mp⟩,fun j => (eq j).mpr⟩

theorem exact_iff (m : RawMolecule) (h : m.ValenceOK) :
    (∀ i : Fin m.atomCount, matchSmall (m.writtenNeighbors i) (shell m i) = true) ↔
      m.WrittenNeighborExact := by
  have hrow (i : Fin m.atomCount) := matchSmall_iff (m.writtenNeighbors i) _ (shell_length m h i)
  simp only [hrow,mem_shell]
  constructor
  · intro check
    apply RawMolecule.WrittenNeighborExact.of_at
    intro i
    obtain ⟨nd,eq⟩ := check i
    exact ⟨nd,fun j hj => ((eq j).mp hj).1,fun j => by simp [eq,j.isLt]⟩
  · intro ok i
    obtain ⟨nd,le,eq⟩ := RawMolecule.WrittenNeighborExact.at m ok i
    refine ⟨nd,fun j => ⟨fun hj => ⟨le j hj, (eq ⟨j,le j hj⟩).mp hj⟩,?_⟩⟩
    exact fun hj => (eq ⟨j,hj.1⟩).mpr hj.2

assert_kernel_only mem_shell
assert_kernel_only shell_length
assert_kernel_only matchSmall_iff
assert_kernel_only exact_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Admit
