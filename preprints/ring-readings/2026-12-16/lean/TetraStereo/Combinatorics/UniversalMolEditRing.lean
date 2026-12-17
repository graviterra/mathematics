import TetraStereo.Combinatorics.UniversalMolEditAtom

/-!
# Cost of opening, closing and rejecting a ring digit

The opening reserves a bond slot and a written-neighbour slot. A
successful close writes *both* slots and records the opener at the
closing atom. The scans include every open ring, even on a hit.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Graph

open OneCenter HexagonCage.Runtime

variable {st : ParseState} {n : ℕ}

/-- Two eager lookups cover the default bond case. Explicit markers on
the closing side are read with the reversed orientation. -/
def kindM (st : ParseState) (op : RingOpening) (i : ℕ) :
    Meter (Except ParserError ParsedBondKind) :=
  (atM st op.atom).both (atM st i) fun l r =>
    match op.bond?, st.pendingBond? with
    | some left, some right =>
      if left = right.reversed then .ok left else .error "conflicting ring-closure bond markers"
    | some left, none => .ok left
    | none, some right => .ok right.reversed
    | none, none => match l,r with
      | some left, some right => .ok (RawMolecule.defaultBondKind left right)
      | _, _ => .error "ring closure refers to a missing atom"

theorem kindM_out (st : ParseState) (op : RingOpening) (i : ℕ) :
    (kindM st op i).out = st.resolveRingBondKind op i := rfl

def openM (st : ParseState) (d i : ℕ) : Meter ParseState :=
  (lenM st.bonds).next fun slot =>
  ((rowM st.order i).next lenM).next fun pos =>
  (snocM st.bonds {source := i,target := i,kind := .unspecified}).both
    (noteM st.order i i) fun bonds order =>
    {st with
      bonds,order,pendingBond? := none,
      rings := {digit := d,atom := i,bond? := st.pendingBond?,bondIndex := slot,orderIndex := pos} :: st.rings}

theorem openM_steps (h : Sized st n) (d i : ℕ) : (openM st d i).steps ≤ 9*n+14 := by
  have := h.bonds
  have := h.order
  have := noteM_steps h.width i i
  have := h.width.lookup i
  simp only [openM,Meter.next,Meter.both,lenM,rowM,snocM]
  omega

def patchM (xs : List (List ℕ)) (i j v : ℕ) : Meter (List (List ℕ)) :=
  (rowM xs i).next fun row => (setM row j v).next fun r => setM xs i r

theorem patchM_out (xs : List (List ℕ)) (i j v : ℕ) :
    (patchM xs i j v).out = xs.set i ((xs.getD i []).set j v) := rfl

def closeM (st : ParseState) (d i : ℕ) (op : RingOpening) (kind : ParsedBondKind) :
    Meter ParseState :=
  (patchM st.order op.atom op.orderIndex i).next fun patched =>
  (noteM patched i op.atom).next fun order =>
  (select st.rings (fun entry => unitOp (!(entry.digit == d)))).both
    (setM st.bonds op.bondIndex {source := op.atom,target := i,kind}) fun rings bonds =>
    {st with rings,bonds,order,pendingBond? := none}

theorem closeM_steps (h : Sized st n) (d i : ℕ) (op : RingOpening) (kind : ParsedBondKind) :
    (closeM st d i op kind).steps ≤ 11*n+15 := by
  have := h.order
  have := h.bonds
  have := h.rings
  have := h.width.lookup op.atom
  have note := noteM_steps (h.width.patch op.atom op.orderIndex i) i op.atom
  rw [List.length_set] at note
  simp only [closeM,Meter.next,Meter.both,select,unitOp,cells_const,loop,
    patchM,setM,rowM]
  omega

def ringM (st : ParseState) (d : ℕ) : Meter (Except ParserError ParseState) :=
  match st.current? with
  | none => unitOp (.error "ring digit appeared before any atom")
  | some i =>
    (first st.rings fun entry => unitOp (entry.digit == d)).next fun
    | none => (openM st d i).localOp Except.ok
    | some op =>
      (kindM st op i).next fun
      | .error err => unitOp (.error err)
      | .ok k => (closeM st d i op k).localOp Except.ok

theorem ringM_out (st : ParseState) (d : ℕ) :
    (ringM st d).out = st.handleRingDigit d := by
  cases c : st.current? with
  | none => simp only [ringM,ParseState.handleRingDigit,c,unitOp]
  | some i =>
    have f : (first st.rings fun entry => unitOp (entry.digit == d)).out = st.findRing? d := rfl
    simp only [ringM,ParseState.handleRingDigit,c,Meter.next,f]
    cases st.findRing? d with
    | none => simp only [openM,Meter.next,Meter.both,Meter.localOp,c,lenM,rowM,snocM,noteM_out]
    | some op =>
      simp only [kindM_out]
      cases st.resolveRingBondKind op i <;> rfl

theorem ringM_steps (h : Sized st n) (d : ℕ) : (ringM st d).steps ≤ 16*n+50 := by
  have := h.rings
  have := h.atoms
  cases c : st.current? with
  | none => simp only [ringM,c,unitOp]; omega
  | some i =>
    simp only [ringM,c,Meter.next,first,unitOp,cells_const,loop]
    cases st.rings.find? (fun entry => entry.digit == d) with
    | none =>
      have := openM_steps h d i
      simp only [Meter.localOp]
      omega
    | some op =>
      have price : (kindM st op i).steps = 2*st.atoms.length+3 := by
        simp only [kindM,Meter.both,atM]; omega
      simp only [price]
      cases (kindM st op i).out with
      | error err => dsimp only; omega
      | ok k =>
        have := closeM_steps h d i op k
        simp only [Meter.localOp]
        omega

assert_kernel_only ringM_out
assert_kernel_only ringM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Graph
