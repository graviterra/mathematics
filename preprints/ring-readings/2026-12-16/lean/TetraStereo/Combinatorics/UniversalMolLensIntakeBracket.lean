import TetraStereo.Combinatorics.UniversalMolLensIntakeDigits

/-!
# Fully charged bracket fields with standard and legacy suffixes

The element, parity and hydrogen dispatches inspect a fixed number of
characters. Isotope digits and both charge scans run through the decimal
meter. We charge the legacy attempt even on a standard success.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake

open OneCenter HexagonCage.Runtime

theorem parity_le (cs : Chars) : (takeBracketParity cs).2.length ≤ cs.length := by
  unfold takeBracketParity
  split <;> simp
  omega

theorem hydrogen_le (cs : Chars) : (takeBracketHydrogen cs).2.length ≤ cs.length := by
  unfold takeBracketHydrogen
  split
  · split <;> simp
    omega
  all_goals simp

def standardM (cs : Chars) :=
  let p := takeBracketParity cs
  let h := takeBracketHydrogen p.2
  (chargeM h.2).localOp fun q =>
    match h.2 with
    | [] => some ({ parity? := p.1, explicitHydrogens := h.1.getD 0 } : BracketAtomSuffix)
    | _ =>
      match q with
      | some (charge,[]) =>
        some { parity? := p.1, explicitHydrogens := h.1.getD 0, charge := charge }
      | _ => none

def legacyM (cs : Chars) :=
  (chargeM cs).localOp fun q =>
    match q with
    | some (charge,rest) =>
      match takeBracketParity rest with
      | (some parity,[]) => some ({ parity? := some parity, charge := charge } : BracketAtomSuffix)
      | _ => none
    | _ => none

def suffixM (cs : Chars) := (standardM cs).both (legacyM cs) fun a b =>
  match a with
  | some x => some x
  | none => b

theorem suffixM_out (cs : Chars) : (suffixM cs).out = parseBracketSuffix? cs := by
  have a : (standardM cs).out = parseStandardBracketSuffix? cs := by
    simp only [standardM,Meter.localOp,chargeM_out,parseStandardBracketSuffix?]
    repeat' split <;> simp_all
  have b : (legacyM cs).out = parseLegacyChargeParitySuffix? cs := by
    simp only [legacyM,Meter.localOp,chargeM_out,parseLegacyChargeParitySuffix?]
    repeat' split <;> simp_all
  simp only [suffixM,Meter.both,a,b,parseBracketSuffix?]
  cases parseStandardBracketSuffix? cs <;> rfl

theorem suffixM_steps (cs : Chars) : (suffixM cs).steps ≤ 6*cs.length + 11 := by
  have h := (hydrogen_le (takeBracketParity cs).2).trans (parity_le cs)
  have a := chargeM_steps (takeBracketHydrogen (takeBracketParity cs).2).2
  have b := chargeM_steps cs
  simp only [suffixM,Meter.both,standardM,legacyM,Meter.localOp]
  omega

def bodyM (cs : Chars) : Meter (Option AtomSpec) :=
  (digitsM cs).next fun d =>
  (decimalM d.1).next fun v =>
    let isotope := if d.1 = [] then none else some v
    match parseElement? d.2 with
    | none => unitOp none
    | some (element,aromatic,rest) =>
      (suffixM rest).localOp fun
        | none => none
        | some x => some { element := element, isotope? := isotope, charge := x.charge, explicitHydrogens? := some x.explicitHydrogens, aromatic := aromatic, tetrahedral? := x.parity? }

theorem bodyM_out (cs : Chars) : (bodyM cs).out = parseBracketAtomBody? cs := by
  simp only [bodyM,Meter.next,digitsM_out,decimalM,parseBracketAtomBody?]
  cases parseElement? (takeDigits cs).2 with
  | none => rfl
  | some x =>
    obtain ⟨e,a,r⟩ := x
    simp only [Meter.localOp,suffixM_out]
    repeat' split <;> simp_all

theorem bodyM_steps (cs : Chars) : (bodyM cs).steps ≤ 7*cs.length+16 := by
  have h := digits_length cs
  have u := digitsM_steps cs
  simp only [bodyM,Meter.next,digitsM_out,decimalM_steps]
  cases e : parseElement? (takeDigits cs).2 with
  | none => simp only [unitOp]; omega
  | some v =>
    obtain ⟨x,b,r⟩ := v
    have a := parseElement?_rest_length_lt e
    have z := suffixM_steps r
    simp only [Meter.localOp]
    omega

assert_kernel_only parity_le
assert_kernel_only hydrogen_le
assert_kernel_only suffixM_out
assert_kernel_only suffixM_steps
assert_kernel_only bodyM_out
assert_kernel_only bodyM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake
