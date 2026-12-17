import TetraStereo.Combinatorics.UniversalMolLensIntakeWalk

/-!
# Size of a parser state after a prefix of the shared token stream

Each token contributes at most one atom, bond slot, ring opening,
predecessor and order row. A row can grow by at most two neighbours
even on unvalidated input. Ring closing replaces the reserved slots.
The bounds also apply when the *next* token fails.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Graph

open OneCenter HexagonCage.Runtime

def Width (xs : List (List ℕ)) (k : ℕ) := ∀ row ∈ xs, row.length ≤ k

variable {xs : List (List ℕ)} {k n : ℕ} {st : ParseState}

theorem Width.lookup (h : Width xs k) (i : ℕ) : (xs.getD i []).length ≤ k := by
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[i]? with
  | none => exact Nat.zero_le _
  | some row => exact h row (List.mem_of_getElem? e)

theorem Width.update (h : Width xs k) (i : ℕ) {row : List ℕ} (len : row.length ≤ k) :
    Width (xs.set i row) k := by
  intro ys hy
  rcases List.mem_or_eq_of_mem_set hy with old | rfl
  · exact h ys old
  exact len

theorem Width.mono (h : Width xs k) {m : ℕ} (le : k ≤ m) : Width xs m :=
  fun row r => (h row r).trans le

theorem Width.extend (h : Width xs k) : Width (xs ++ [[]]) k := by
  intro ys hy
  simp only [List.mem_append,List.mem_singleton] at hy
  rcases hy with old | rfl
  · exact h ys old
  exact Nat.zero_le _

theorem Width.note (h : Width xs k) (i j : ℕ) :
    Width (ParseState.noteOrder xs i j) (k+1) := by
  apply (h.mono (Nat.le_succ _)).update
  simpa using h.lookup i

theorem Width.patch (h : Width xs k) (i j v : ℕ) :
    Width (xs.set i ((xs.getD i []).set j v)) k := by
  apply h.update
  simpa using h.lookup i

structure Sized (st : ParseState) (n : ℕ) : Prop where
  atoms : st.atoms.length ≤ n
  bonds : st.bonds.length ≤ n
  rings : st.rings.length ≤ n
  introLength : st.introductionPredecessors.length ≤ n
  order : st.order.length ≤ n
  width : Width st.order (2*n)

theorem empty_sized : Sized {} 0 := by constructor <;> simp [Width]

theorem Sized.weaken (h : Sized st n) : Sized st (n+1) :=
  ⟨h.atoms.step,h.bonds.step,h.rings.step,h.introLength.step,h.order.step,
    h.width.mono (by omega)⟩

theorem Sized.insert (h : Sized st n) (a : AtomSpec) : Sized (st.addAtom a) (n+1) := by
  have pre : (if st.introductionPredecessors.length = st.atoms.length then
      st.introductionPredecessors ++ [st.current?] else st.introductionPredecessors).length ≤ n+1 := by
    split
    · simpa using h.introLength
    exact h.introLength.step
  have w := h.width.extend
  cases e : st.current? with
  | none =>
    rw [e] at pre
    simp only [ParseState.addAtom,e]
    refine ⟨?_,h.bonds.step,h.rings.step,pre,?_,w.mono (by omega)⟩
    · simpa using h.atoms
    simpa using h.order
  | some i =>
    rw [e] at pre
    simp only [ParseState.addAtom,e,ParseState.addBond]
    refine ⟨?_,?_,h.rings.step,pre,?_,((w.note i _).note _ i).mono (by omega)⟩
    · simpa using h.atoms
    · simpa using h.bonds
    simpa [ParseState.noteOrder] using h.order

theorem Sized.ring (h : Sized st n) (d : ℕ) {u : ParseState}
    (e : st.handleRingDigit d = .ok u) : Sized u (n+1) := by
  unfold ParseState.handleRingDigit at e
  cases c : st.current? with
  | none => simp [c] at e
  | some i =>
    cases f : st.findRing? d with
    | none =>
      simp [c,f] at e
      subst u
      refine ⟨h.atoms.step,?_,Nat.succ_le_succ h.rings,h.introLength.step,?_,
        (h.width.note i i).mono (by omega)⟩
      · simpa using h.bonds
      simpa [ParseState.noteOrder] using h.order.step
    | some op =>
      cases knd : st.resolveRingBondKind op i with
      | error err => simp [c,f,knd,bind,Except.bind] at e
      | ok kind =>
        simp [c,f,knd,bind,Except.bind] at e
        subst u
        refine ⟨h.atoms.step,?_,List.length_filter_le _ _ |>.trans h.rings.step,
          h.introLength.step,?_,((h.width.patch op.atom op.orderIndex i).note i op.atom).mono
            (by omega)⟩
        · simpa [ParseState.eraseRing] using h.bonds.step
        simpa [ParseState.noteOrder] using h.order.step

theorem Sized.edit (h : Sized st n) (cost : Edits) (t : Token) {u : ParseState}
    (e : (editM cost st t).out = .ok u) : Sized u (n+1) := by
  cases t with
  | dot | bond _ =>
    simp only [editM,unitOp,Except.ok.injEq] at e
    subst u
    exact ⟨h.atoms.step,h.bonds.step,h.rings.step,h.introLength.step,h.order.step,h.weaken.width⟩
  | start =>
    cases c : st.current? <;> simp [editM,unitOp,ParseState.pushBranch,c] at e
    subst u
    exact ⟨h.atoms.step,h.bonds.step,h.rings.step,h.introLength.step,h.order.step,h.weaken.width⟩
  | stop =>
    cases c : st.branches <;> simp [editM,unitOp,ParseState.popBranch,c] at e
    subst u
    exact ⟨h.atoms.step,h.bonds.step,h.rings.step,h.introLength.step,h.order.step,h.weaken.width⟩
  | atom a => simp only [editM,Except.ok.injEq] at e; subst u; exact h.insert a
  | ring d => exact h.ring d e
  | fail _ => cases e

theorem Sized.walk (h : Sized st n) {cost : Edits} {ts : List Token} {u : ParseState}
    (e : (graphM cost ts st).out = .ok u) : Sized u (n+ts.length) := by
  induction ts generalizing n st with
  | nil => simp only [graphM,unitOp,Except.ok.injEq] at e; subst u; exact h
  | cons t ts ih =>
    cases step : (editM cost st t).out with
    | error err => simp [graphM,Meter.next,step,unitOp] at e
    | ok s =>
      simp only [graphM,Meter.next,step] at e
      rw [List.length_cons,← Nat.add_assoc, Nat.add_right_comm]
      exact ih (h.edit cost t step) e

theorem graphM_sized {cost : Edits} {ts : List Token} {st : ParseState}
    (h : (graphM cost ts {}).out = .ok st) : Sized st ts.length := by
  simpa using empty_sized.walk h

assert_kernel_only Sized.edit
assert_kernel_only graphM_sized

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake.Graph
