import TetraStereo.OneCenter.OpenSMILESParserFuelUnreachability
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Metered decimal scans for the public OpenSMILES parser

One character, a reference and an arbitrary integer are arithmetic RAM
words. Multiplying the accumulated magnitude by ten and adding a digit
is a local operation. This excludes bit complexity for long numbers.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake

open OneCenter HexagonCage.Runtime

abbrev Chars := List Char

def digitsM : Chars → Meter (Chars × Chars)
  | [] => unitOp ([],[])
  | c::cs =>
    match digit? c with
    | none => unitOp ([],c::cs)
    | some _ => (digitsM cs).localOp fun d => (c::d.1,d.2)

theorem digitsM_out (cs : Chars) : (digitsM cs).out = takeDigits cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [digitsM,takeDigits]
    cases digit? c <;> simp only [unitOp,Meter.localOp,ih]

theorem digitsM_steps (cs : Chars) : (digitsM cs).steps ≤ cs.length + 1 := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    rw [digitsM,List.length_cons]
    cases digit? c <;> simp only [unitOp,Meter.localOp] <;> omega

theorem digits_length (cs : Chars) : (takeDigits cs).1.length + (takeDigits cs).2.length =
    cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [takeDigits]
    cases digit? c <;> simp only [List.length_cons,List.length_nil] <;> omega

def decimalM (cs : Chars) : Meter ℕ :=
  ⟨digitsToNat cs,cells cs (fun _ => 1)⟩

theorem decimalM_steps (cs : Chars) : (decimalM cs).steps = 1 + 2*cs.length := by
  rw [decimalM]
  simp [cells_const,loop,mul_comm]

def magnitudeM (neg : Bool) (cs : Chars) : Meter (Option (Int × Chars)) :=
  (digitsM cs).next fun d =>
  if d.1.isEmpty then unitOp (some (if neg then -1 else 1,cs))
  else (decimalM d.1).localOp fun v =>
    if v = 0 then none else some (if neg then -Int.ofNat v else Int.ofNat v,d.2)

def chargeM : Chars → Meter (Option (Int × Chars))
  | '+' :: '+' :: rest => unitOp (some (2,rest))
  | '+' :: rest => magnitudeM false rest
  | '-' :: '-' :: rest => unitOp (some (-2,rest))
  | '-' :: rest => magnitudeM true rest
  | _ => unitOp none

theorem chargeM_out (cs : Chars) : (chargeM cs).out = parseBracketChargePrefix? cs := by
  unfold chargeM parseBracketChargePrefix?
  split <;> simp only [magnitudeM,Meter.next,digitsM_out,Meter.localOp,decimalM,
    unitOp,Bool.false_eq_true,if_false,if_true]
  all_goals split <;> rfl

theorem magnitudeM_steps (neg : Bool) (cs : Chars) :
    (magnitudeM neg cs).steps ≤ 3*cs.length+4 := by
  have := digitsM_steps cs
  have := digits_length cs
  simp only [magnitudeM,Meter.next,digitsM_out]
  split
  · simp only [unitOp]; omega
  simp only [Meter.localOp,decimalM_steps]
  omega

theorem chargeM_steps (cs : Chars) :
    (chargeM cs).steps ≤ 3*cs.length+4 := by
  unfold chargeM
  split <;> simp only [unitOp,List.length_cons]
  all_goals first | omega | exact (magnitudeM_steps _ _).trans (by omega)

assert_kernel_only digitsM_out
assert_kernel_only digitsM_steps
assert_kernel_only digits_length
assert_kernel_only decimalM_steps
assert_kernel_only chargeM_out
assert_kernel_only magnitudeM_steps
assert_kernel_only chargeM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Lens.Intake
