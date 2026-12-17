import TetraStereo.Combinatorics.UniversalMolLensIntakeRun

/-!
# Closing a parsed graph

Resolve bond defaults, validate endpoints against one shared atom count and
check uniqueness on unordered pairs of endpoints. At a pair comparison both
keys are constructed locally, so reversed and differently typed duplicates
are rejected just as in the parser. The eager arithmetic RAM implementation
charges two atom lookups even when an explicit bond needs neither.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish

open OneCenter HexagonCage.Runtime

/-- A list lookup visits the requested prefix or reaches the end first. -/
def atomM (m : RawMolecule) (i : ℕ) : Meter (Option AtomSpec) :=
  ⟨m.atomAt? i, min i m.atoms.length + 1⟩

def bondM (m : RawMolecule) (b : RawBond) : Meter RawBond :=
  (atomM m b.source).both (atomM m b.target) fun l r =>
    match b.kind with
    | .unspecified =>
      { b with kind := match l, r with
        | some a, some c => RawMolecule.defaultBondKind a c
        | _, _ => .single }
    | _ => b

def normalizeM (m : RawMolecule) : Meter RawMolecule :=
  (emit m.bonds (bondM m)).localOp fun bs => {m with bonds := bs}

theorem normalizeM_out (m : RawMolecule) :
    (normalizeM m).out = m.normalizeUnspecifiedBonds := rfl

theorem normalizeM_steps (m : RawMolecule) (n : ℕ) (ha : m.atoms.length ≤ n)
    (hb : m.bonds.length ≤ n) :
    (normalizeM m).steps ≤ loop n (2*n+3) + 1 := by
  apply Nat.add_le_add_right
  apply cells_le hb
  intro b _
  simp only [bondM, atomM, Meter.both]
  omega

/-- Compare every unordered pair of records exactly once. -/
def uniqueM : List RawBond → Meter Bool
  | [] => unitOp true
  | b::bs =>
    (forAll bs fun c => unitOp (decide (c.edgeKey ≠ b.edgeKey))).and (uniqueM bs)

theorem uniqueM_out (bs : List RawBond) :
    (uniqueM bs).out = decide (bs.map RawBond.edgeKey).Nodup := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    apply Bool.eq_iff_iff.mpr
    simp [uniqueM, forAll, unitOp, Meter.and, Meter.both, ih, List.mem_map]

theorem uniqueM_steps (bs : List RawBond) :
    (uniqueM bs).steps = bs.length * (bs.length + 1) + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [uniqueM, Meter.and, Meter.both, forAll, unitOp, cells_const, ih,
      List.length_cons, loop]
    ring

def countM {α : Type} (xs : List α) : Meter ℕ :=
  ⟨xs.length,xs.length+1⟩

def admissibleM (m : RawMolecule) : Meter Bool :=
  (countM m.atoms).next fun n =>
    (forAll m.bonds fun b => unitOp (decide (b.source < n) &&
      decide (b.target < n) && decide (b.source ≠ b.target))).and (uniqueM m.bonds)

theorem admissibleM_out (m : RawMolecule) :
    (admissibleM m).out = m.admissible? := by
  simp only [admissibleM, countM, Meter.next, Meter.and, Meter.both, uniqueM_out]
  rfl

def admissionCost (n : ℕ) := n+1 + (loop n 1 + (n*(n+1)+1) + 1) + 1

theorem admissibleM_steps (m : RawMolecule) (n : ℕ) (ha : m.atoms.length ≤ n)
    (hb : m.bonds.length ≤ n) :
    (admissibleM m).steps ≤ admissionCost n := by
  simp only [admissionCost, admissibleM, countM, Meter.next, Meter.and, Meter.both, forAll,
    unitOp, cells_const, uniqueM_steps]
  gcongr

def releaseM (m : RawMolecule) : Meter (Except ParserError RawMolecule) :=
  (normalizeM m).next fun g =>
    (admissibleM g).localOp fun ok =>
      if ok then .ok g
      else .error "parsed molecule contains a self-loop, invalid endpoint, or duplicate edge"

def gate (s : ParseState) : Option ParserError :=
  if s.branches = [] then
    if s.rings = [] then
      if s.pendingBond? = none then none
      else some "dangling bond marker at end of input"
    else some "unclosed ring digit"
  else some "unclosed branch"

/-- Each comparison against an empty list or option needs only the outer tag. -/
def finalizeM (s : ParseState) : Meter (Except ParserError RawMolecule) :=
  (unitOp (gate s)).next fun
  | none => releaseM s.molecule
  | some err => unitOp (.error err)

theorem finalizeM_out (s : ParseState) :
    (finalizeM s).out = finalizeParseState s := by
  simp only [finalizeM, unitOp, Meter.next, releaseM, Meter.localOp, admissibleM_out,
    normalizeM_out, gate, finalizeParseState]
  split_ifs <;> rfl

def finalCost (n : ℕ) := 1 + (loop n (2*n+3) + 1 + (admissionCost n + 1) + 1) + 1

theorem finalizeM_steps (s : ParseState) (n : ℕ) (ha : s.atoms.length ≤ n)
    (hb : s.bonds.length ≤ n) :
    (finalizeM s).steps ≤ finalCost n := by
  simp only [finalizeM, unitOp, Meter.next, finalCost]
  cases gate s with
  | some _ => simp only; omega
  | none =>
    have h := normalizeM_steps s.molecule n ha hb
    have k : (normalizeM s.molecule).out.bonds.length ≤ n := by
      rw [normalizeM_out,RawMolecule.normalizeUnspecifiedBonds]
      simpa only [List.length_map] using hb
    have f := admissibleM_steps (normalizeM s.molecule).out n ha k
    simp only [releaseM, Meter.next, Meter.localOp]
    omega

/-- A successful finalization changes only bond kinds. -/
theorem released {s : ParseState} {m : RawMolecule}
    (h : finalizeParseState s = .ok m) : m = s.molecule.normalizeUnspecifiedBonds := by
  simp only [finalizeParseState] at h
  split_ifs at h
  cases h
  rfl

assert_kernel_only normalizeM_out
assert_kernel_only normalizeM_steps
assert_kernel_only uniqueM_out
assert_kernel_only uniqueM_steps
assert_kernel_only admissibleM_out
assert_kernel_only admissibleM_steps
assert_kernel_only finalizeM_out
assert_kernel_only finalizeM_steps
assert_kernel_only released
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Finish
