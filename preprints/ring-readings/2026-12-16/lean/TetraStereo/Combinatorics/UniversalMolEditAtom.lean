import TetraStereo.Combinatorics.UniversalMolEditState

/-!
# Metering atom insertion and order maintenance

Use the eager RAM semantics of HexagonRuntimeMeter. A fixed record
projection, construction, integer comparison or local case distinction
is a local operation. Every length, snoc, indexed read and indexed
replacement pays the full list length plus one, even on an early return.
For order updates the outer list and the selected row are charged
separately. The implementation shares the length used as the new ID.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Graph

open OneCenter HexagonCage.Runtime

variable {A : Type} {st : ParseState} {n : ℕ}

def lenM (xs : List A) : Meter ℕ := ⟨xs.length,xs.length+1⟩

def snocM (xs : List A) (v : A) : Meter (List A) := ⟨xs ++ [v],xs.length+1⟩

def setM (xs : List A) (i : ℕ) (v : A) : Meter (List A) := ⟨xs.set i v,xs.length+1⟩

def rowM (xs : List (List ℕ)) (i : ℕ) : Meter (List ℕ) := ⟨xs.getD i [],xs.length+1⟩

def atM (st : ParseState) (i : ℕ) : Meter (Option AtomSpec) :=
  ⟨st.molecule.atomAt? i,st.atoms.length+1⟩

def noteM (xs : List (List ℕ)) (i j : ℕ) : Meter (List (List ℕ)) :=
  (rowM xs i).next fun row => (snocM row j).next fun r => setM xs i r

theorem noteM_out (xs : List (List ℕ)) (i j : ℕ) :
    (noteM xs i j).out = ParseState.noteOrder xs i j := rfl

theorem noteM_steps {xs : List (List ℕ)} {k : ℕ} (w : Width xs k) (i j : ℕ) :
    (noteM xs i j).steps ≤ 2*xs.length + k + 5 := by
  have := w.lookup i
  simp only [noteM,Meter.next,rowM,snocM,setM]
  omega

/-- Eager lookup of both atoms covers defaulting as well as explicit bonds. -/
def bondM (st : ParseState) (i j : ℕ) (b : Option ParsedBondKind) : Meter ParseState :=
  ((atM st i).both (atM st j) fun l r =>
    match b with
    | some kind => kind
    | none => match l,r with
      | some left, some right => RawMolecule.defaultBondKind left right
      | _, _ => ParsedBondKind.single).next fun kind =>
  (snocM st.bonds {source := i,target := j,kind}).localOp fun bs => {st with bonds := bs}

theorem bondM_out (st : ParseState) (i j : ℕ) (b : Option ParsedBondKind) :
    (bondM st i j b).out = st.addBond i j b := rfl

theorem bondM_steps (st : ParseState) (i j : ℕ) (b : Option ParsedBondKind) :
    (bondM st i j b).steps = 2*st.atoms.length + st.bonds.length + 6 := by
  simp only [bondM,atM,Meter.both,Meter.next,Meter.localOp,snocM]
  omega

/-- The predecessor append is charged even when its length check fails. -/
def insertM (st : ParseState) (a : AtomSpec) : Meter ParseState :=
  (lenM st.atoms).next fun j =>
  ((lenM st.introductionPredecessors).both
    (snocM st.introductionPredecessors st.current?) fun k ps =>
    if k = j then ps else st.introductionPredecessors).next fun intro =>
  ((snocM st.atoms a).both (snocM st.order []) fun atoms order =>
    {st with atoms, order, introductionPredecessors := intro}).next fun s =>
  match st.current? with
  | none => unitOp {s with current? := some j,pendingBond? := none}
  | some i =>
    (bondM s i j st.pendingBond?).next fun linked =>
    (noteM linked.order i j).next fun rows =>
    (noteM rows j i).localOp fun order =>
    {linked with current? := some j,pendingBond? := none,order}

theorem insertM_out (st : ParseState) (a : AtomSpec) :
    (insertM st a).out = st.addAtom a := by
  cases e : st.current? <;> simp only [insertM,ParseState.addAtom,e,Meter.next,
    Meter.localOp,Meter.both,snocM,lenM,unitOp,bondM_out,noteM_out] <;> rfl

theorem insertM_steps (h : Sized st n) (a : AtomSpec) :
    (insertM st a).steps ≤ 16*n+50 := by
  have ha := h.atoms
  have hb := h.bonds
  have hi := h.introLength
  have ho := h.order
  cases e : st.current? with
  | none =>
    simp only [insertM,e,Meter.next,Meter.both,lenM,snocM,unitOp]
    omega
  | some i =>
    have firstRow := noteM_steps h.width.extend i st.atoms.length
    have lastRow := noteM_steps (h.width.extend.note i st.atoms.length) st.atoms.length i
    have length : (ParseState.noteOrder (st.order ++ [[]]) i st.atoms.length).length =
        st.order.length+1 := by simp [ParseState.noteOrder]
    rw [length] at lastRow
    simp only [insertM,e,Meter.next,Meter.both,Meter.localOp,lenM,snocM,bondM_out,bondM_steps,
      ParseState.addBond,noteM_out,List.length_append,List.length_cons,List.length_nil]
    simp only [List.length_append,List.length_cons,List.length_nil] at firstRow
    omega

assert_kernel_only noteM_steps
assert_kernel_only insertM_out
assert_kernel_only insertM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Graph
