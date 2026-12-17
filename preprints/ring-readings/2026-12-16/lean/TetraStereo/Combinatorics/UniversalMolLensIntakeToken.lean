import TetraStereo.Combinatorics.UniversalMolLensIntakeBracket

/-!
# Bracket scanning and atom selection

The delimiter scan stops at the matching closing character. Its cost on
success is measured by consumed characters, including that delimiter.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake

open OneCenter HexagonCage.Runtime

def scanM : Chars → Meter (Option (Chars × Chars))
  | [] => unitOp none
  | ']'::cs => unitOp (some ([],cs))
  | c::cs => (scanM cs).localOp fun
    | none => none
    | some (b,r) => some (c::b,r)

theorem scanM_out (cs : Chars) : (scanM cs).out = takeBracketBody? cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c = ']'
    · subst c; rfl
    simp [scanM,Meter.localOp,ih,takeBracketBody?]
    cases takeBracketBody? cs <;> rfl

theorem scanM_steps (cs : Chars) : (scanM cs).steps ≤ cs.length + 1 := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    by_cases h : c = ']'
    · subst c; simp [scanM,unitOp]
    simp [scanM,Meter.localOp,ih]

theorem scan_success {cs b r : Chars} (e : takeBracketBody? cs = some (b,r)) :
    (scanM cs).steps = b.length+1 ∧ cs.length = b.length+1+r.length := by
  induction cs generalizing b r with
  | nil => cases e
  | cons c cs ih =>
    by_cases h : c = ']'
    · subst c; simp [takeBracketBody?] at e
      obtain ⟨rfl,rfl⟩ := e
      simp [scanM,unitOp,add_comm]
    cases a : takeBracketBody? cs with
    | none => simp [takeBracketBody?,a] at e
    | some v =>
      obtain ⟨x,y⟩ := v
      simp [takeBracketBody?,a] at e
      obtain ⟨rfl,rfl⟩ := e
      have u := ih a
      simp [scanM,Meter.localOp,u.1]
      omega

def atomM : Chars → Meter (Option (AtomSpec × Chars))
  | '['::cs => (scanM cs).next fun
    | none => unitOp none
    | some (b,r) => (bodyM b).localOp fun
      | none => none
      | some a => some (a,r)
  | cs => unitOp (match parseElement? cs with
    | none => none
    | some (el,ar,r) => some ({element := el,aromatic := ar},r))

theorem atomM_out (cs : Chars) : (atomM cs).out = parseAtomToken? cs := by
  unfold atomM parseAtomToken?
  split
  · rename_i ds
    simp only [Meter.next,scanM_out]
    cases takeBracketBody? ds with
    | none => rfl
    | some v =>
      obtain ⟨b,r⟩ := v
      simp only [Meter.localOp,bodyM_out]
      cases parseBracketAtomBody? b <;> rfl
  simp only [unitOp]
  cases parseElement? cs <;> rfl

theorem atomM_steps (cs : Chars) : (atomM cs).steps ≤ 8*cs.length+19 := by
  unfold atomM
  split
  · rename_i ds
    simp only [Meter.next,scanM_out,List.length_cons]
    cases h : takeBracketBody? ds with
    | none =>
      have := scanM_steps ds
      simp only [unitOp]
      omega
    | some v =>
      obtain ⟨b,r⟩ := v
      have := scan_success h
      have := bodyM_steps b
      simp only [Meter.localOp]
      omega
  simp [unitOp]

assert_kernel_only scanM_out
assert_kernel_only scanM_steps
assert_kernel_only scan_success
assert_kernel_only atomM_out
assert_kernel_only atomM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake
