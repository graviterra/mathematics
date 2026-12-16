import TetraStereo.Combinatorics.UniversalConicTripleBasic

/-! # Polarization with three pairs of orthogonal directions

The six normalized squared projections are linear coordinates on the
space of symmetric 3 by 3 matrices. The inverse below is over the
rationals. Its trace has positive coefficients on the three upper
bounds and negative coefficients on all three lower bounds.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

private def diagonal (i : Fin 3) : Dial 6 :=
  ⟨0,Fin.append (fun k => if k = i then 8800/8307 else 280/8307)
    (fun k => if k = i then -47/4473 else -260/4473)⟩

/-- The argument is the missing coordinate, e.g. 2 for the 01 entry. -/
private def mixed (i : Fin 3) : Dial 6 :=
  ⟨0,Fin.append (fun k => if k = i then -773/8307 else -4820/8307)
    (fun k => if k = i then 4780/4473 else 827/8946)⟩

def decode : Fin 3 → Fin 3 → Dial 6 :=
  ![![diagonal 0,mixed 2,mixed 1],![mixed 2,diagonal 1,mixed 0],
    ![mixed 1,mixed 0,diagonal 2]]

private def upper (x y z : ℝ) : Fin 3 → ℝ :=
  ![(40*x+y+z)^2/1602,(x+40*y+z)^2/1602,(x+y+40*z)^2/1602]

private def lower (x y z : ℝ) : Fin 3 → ℝ :=
  ![(-x+20*y+20*z)^2/801,(20*x-y+20*z)^2/801,(20*x+20*y-z)^2/801]

theorem measured_eq (m : V) : measured m =
    Fin.append (upper (m 0) (m 1) (m 2)) (lower (m 0) (m 1) (m 2)) := by
  unfold measured
  congr 1
  · funext i
    rw [axis_sq]
    fin_cases i <;> norm_num [axis,upper,lift,PiLp.inner_apply,Fin.sum_univ_succ,
      Matrix.cons_val_two] <;> ring
  funext i
  rw [carrier_sq]
  fin_cases i <;> norm_num [carrier,lower,lift,PiLp.inner_apply,Fin.sum_univ_succ,
    Matrix.cons_val_two] <;> ring

private theorem evaluate (a b : Fin 3 → ℚ) (u v : Fin 3 → ℝ) :
    (Dial.mk 0 (Fin.append a b)).atPoint (Fin.append u v) =
      (a 0:ℝ)*u 0 + a 1*u 1 + a 2*u 2 + (b 0:ℝ)*v 0 + b 1*v 1 + b 2*v 2 := by
  simp only [Dial.atPoint,
    Rat.cast_zero,zero_add,Fin.sum_univ_succ,Finset.sum_empty,Finset.univ_eq_empty,
    add_zero]
  change (a 0:ℝ)*u 0 + (a 1*u 1 + (a 2*u 2 + (b 0*v 0 + (b 1*v 1 + b 2*v 2)))) = _
  ring

theorem balance_measured (m : V) : balance.atPoint (measured m) = ‖m‖^2 := by
  rw [measured_eq,balance,evaluate,← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply,Fin.sum_univ_succ]
  norm_num [upper,lower,Matrix.cons_val_two]
  ring

set_option maxHeartbeats 1500000 in
theorem decode_measured (m : V) (i j : Fin 3) :
    (decode i j).atPoint (measured m) = m i * m j := by
  rw [measured_eq]
  fin_cases i <;> fin_cases j <;>
    norm_num [decode,diagonal,mixed,evaluate,upper,lower,Matrix.cons_val_two,
      show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide] <;> ring!

assert_kernel_only balance_measured
assert_kernel_only decode_measured
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple
