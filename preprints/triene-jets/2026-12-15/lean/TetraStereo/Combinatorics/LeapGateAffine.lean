import TetraStereo.Combinatorics.LeapGateFiber

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! Every input, output and structural residual is a rational affine
expression in individual entries of the observed triene table. -/

inductive Raw (k : ℕ) : Wire k → Prop
  | coord (i : Fin k) (j : Fin 6) : Raw k (fun z => z i j)
  | const (q : ℚ) : Raw k (fun _ => q)
  | add {f g : Wire k} : Raw k f → Raw k g → Raw k (fun z => f z + g z)
  | scale (q : ℚ) {f : Wire k} : Raw k f → Raw k (fun z => q * f z)

variable {n k m : ℕ} {f g : Wire k} {D : Layout n k}

theorem Raw.sub (hf : Raw k f) (hg : Raw k g) : Raw k (fun z => f z - g z) := by
  simpa only [Rat.cast_neg,Rat.cast_one,neg_one_mul,sub_eq_add_neg] using
    hf.add (hg.scale (-1))

theorem Raw.sum {ι : Type} (s : Finset ι) (u : ι → Wire k)
    (hu : ∀ i, Raw k (u i)) : Raw k (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Raw.const (k := k) 0)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hu i).add ih

theorem Raw.dial (i : Fin k) (d : Dial 6) : Raw k (fun z => d.atPoint (z i)) :=
  (Raw.const d.base).add (Raw.sum Finset.univ
    (fun j z => (d.slope j : ℝ) * z i j) (fun j => (Raw.coord i j).scale (d.slope j)))

theorem Raw.h (i : Fin k) : Raw k (fun z => H (z i)) :=
  .dial i (decode 0 0)

theorem Raw.x (i : Fin k) : Raw k (fun z => X (z i)) := by
  have t := (((Raw.dial i (decode 0 1)).scale (-1)).add
    ((Raw.dial i (decode 0 2)).scale (3/4))).scale (5/3)
  simpa only [X,Rat.cast_neg,Rat.cast_one,neg_one_mul,Rat.cast_div,Rat.cast_ofNat] using t

theorem Raw.s (i : Fin k) : Raw k (fun z => S (z i)) := by
  have t := ((Raw.dial i (decode 1 1)).sub
    ((Raw.dial i (decode 1 2)).scale (3/2))).add ((Raw.dial i (decode 2 2)).scale (9/16))
  simpa only [S,Rat.cast_div,Rat.cast_ofNat] using t

theorem Aff.raw (hf : Aff k f) : Raw k f := by
  induction hf with
  | x i => exact .x i
  | s i => exact .s i
  | const q => exact .const q
  | add _ _ ih jh => exact ih.add jh
  | scale q _ ih => exact ih.scale q

theorem Layout.Good.raw_rows (h : D.Good) (i : Fin k) :
    Raw k (fun z => H (z i)-9/25) ∧ Raw k (fun z => X (z i)-D.drive i z) := by
  refine ⟨?_,(Raw.x i).sub (h.drive i).raw⟩
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (Raw.h i).sub (.const (9/25))

assert_kernel_only Aff.raw
assert_kernel_only Layout.Good.raw_rows

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
