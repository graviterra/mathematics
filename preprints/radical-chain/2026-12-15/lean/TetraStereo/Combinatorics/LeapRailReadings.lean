import TetraStereo.Combinatorics.LeapRailUpper
import TetraStereo.Combinatorics.LeapRailGeometry

/-! # Algebraic fields for the six triene measurements

Every entry in an axis or carrier vector is nonzero. One squared observation
per ring, summed with any nonzero rational weights, therefore reaches the
upper bound for the entire field of projector entries.
-/
namespace TetraStereo.Combinatorics.Universal.Rail
open HexagonStrip Patch Patch.Fiber Patch.Fiber.Conic.Triple
open scoped IntermediateField InnerProductSpace
noncomputable section

theorem rational_square (i : ℕ) (j : Fin 3) :
    point i j ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ) := by
  rw [coord_sq,A,x]
  exact div_mem (add_mem (one_mem _) (mul_mem (intCast_mem _ _)
    (div_mem (natCast_mem _ _) (natCast_mem _ _)))) (by simp)

def row : Fin 6 → Q := Fin.append axis carrier

def divisor : Fin 6 → ℚ :=
  Fin.append (fun _ : Fin 3 => 1602) (fun _ : Fin 3 => 801)

theorem row_nonzero : ∀ i j, row i j ≠ 0 := by decide +kernel
theorem divisor_nonzero : ∀ i, divisor i ≠ 0 := by decide +kernel

theorem raw_formula (m : V) (r : Fin 6) (w : ℚ) :
    (w:ℝ) * measured m r =
      probeSq (row r) (w / divisor r) (fun j => m j) := by
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ r
  · intro j
    rw [measured_upper,axis_sq,row,divisor,Fin.append_left,Fin.append_left]
    simp only [probeSq,PiLp.inner_apply,lift,Fin.sum_univ_succ]
    norm_num
    ring
  intro j
  rw [measured_lower,carrier_sq,row,divisor,Fin.append_right,Fin.append_right]
  simp only [probeSq,PiLp.inner_apply,lift,Fin.sum_univ_succ]
  norm_num
  ring

theorem measured_of_products (m : V) (K : IntermediateField ℚ ℝ)
    (h : ∀ i j, m i * m j ∈ K) (r : Fin 6) : measured m r ∈ K := by
  have e (a : Q) : ⟪m,lift a⟫_ℝ^2 / ‖lift a‖^2 ∈ K := by
    have t : ⟪m,lift a⟫_ℝ = ∑ i, (a i : ℝ) * m i := by simp [PiLp.inner_apply,lift]
    rw [t,← real_inner_self_eq_norm_sq,← lift_dot,pow_two,Finset.sum_mul]
    refine K.div_mem (K.sum_mem fun i _ => ?_) (SubfieldClass.ratCast_mem K _)
    rw [Finset.mul_sum]
    refine K.sum_mem fun j _ => ?_
    rw [mul_mul_mul_comm]
    exact K.mul_mem (K.mul_mem (SubfieldClass.ratCast_mem K _) (SubfieldClass.ratCast_mem K _))
      (h i j)
  refine Fin.addCases (m := 3) (n := 3) ?_ ?_ r
  · intro i
    rw [measured_upper,real_inner_comm]
    exact e _
  intro i
  rw [measured_lower]
  exact e _

variable {ι : Type}

def projectors (m : ι → V) :=
  fieldOf fun z : ι × Fin 3 × Fin 3 => m z.1 z.2.1 * m z.1 z.2.2

def measurements (m : ι → V) :=
  fieldOf fun z : ι × Fin 6 => measured (m z.1) z.2

def coordinatesField (m : ι → V) :=
  fieldOf fun z : ι × Fin 3 => m z.1 z.2

theorem measurements_eq (m : ι → V) : measurements m = projectors m := by
  apply le_antisymm
  · apply field_le
    intro z
    exact measured_of_products _ _ (fun i j =>
      field_mem (fun q : ι × Fin 3 × Fin 3 => m q.1 q.2.1 * m q.1 q.2.2) (z.1,i,j)) _
  apply field_le
  intro z
  rw [← decode_measured,FM.Dial.atPoint]
  apply add_mem (SubfieldClass.ratCast_mem _ _)
  apply (measurements m).sum_mem
  intro i _
  exact mul_mem (SubfieldClass.ratCast_mem _ _)
    (field_mem (fun q : ι × Fin 6 => measured (m q.1) q.2) (z.1,i))

variable [Fintype ι]

theorem weighted_degree (k : ι → ℕ) (inj : Function.Injective k)
    (r : ι → Fin 6) (w : ι → ℚ) (hw : ∀ i, w i ≠ 0) :
    let m := fun i => normal (k i)
    let v := ∑ i, (w i : ℝ) * measured (m i) (r i)
    Degree (measurements m) (4^Fintype.card ι) ∧
      (minpoly ℚ v).natDegree = 4^Fintype.card ι ∧
      ℚ⟮v⟯ = measurements m := by
  dsimp only
  obtain ⟨F⟩ := chain_flips k inj
  let t := fun i => point (k i)
  have nz (i j) : t i j ≠ 0 := (point_pos _ _).ne'
  obtain ⟨E,mem,dim,b⟩ := products_upper t nz (fun _ _ => rational_square _ _)
  have le : measurements (fun i => normal (k i)) ≤ E := by
    rw [measurements_eq]
    exact field_le fun z => mem z.1 z.2.1 z.2.2
  refine primitive_from le dim b ?_ ?_
  · apply (measurements _).sum_mem
    intro i _
    exact mul_mem (SubfieldClass.ratCast_mem _ _)
      (field_mem (fun z : ι × Fin 6 => measured (normal (k z.1)) z.2) (i,r i))
  simp_rw [raw_formula]
  exact sum_probe_lower t F (fun i => row (r i)) (fun i => w i / divisor (r i))
    (fun i j => row_nonzero _ _) (fun i => div_ne_zero (hw i) (divisor_nonzero _)) nz

theorem joint_coordinates (k : ι → ℕ) (inj : Function.Injective k) :
    let m := fun i => normal (k i)
    let s := ∑ i, ∑ j, m i j
    Degree (coordinatesField m) (8^Fintype.card ι) ∧
      (minpoly ℚ s).natDegree = 8^Fintype.card ι ∧ ℚ⟮s⟯ = coordinatesField m := by
  obtain ⟨F⟩ := chain_flips k inj
  have h := joint_roots (fun z : ι × Fin 3 => point (k z.1) z.2) F
    (fun _ => (point_pos _ _).ne') (fun _ => rational_square _ _)
  rw [Fintype.card_prod,Fintype.card_fin,mul_comm,pow_mul,Fintype.sum_prod_type] at h
  exact h

theorem single_coordinate (i : ℕ) (j : Fin 3) :
    (minpoly ℚ (normal i j)).natDegree = 2 := by
  obtain ⟨F⟩ := chain_flips (fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim _ _)
  exact root_single F ((),j) (point_pos i j).ne' (rational_square i j)

theorem single_reading (i : ℕ) (r : Fin 6) :
    (minpoly ℚ (measured (normal i) r)).natDegree = 4 := by
  have h := weighted_degree (fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => r) (fun _ => 1) (fun _ => one_ne_zero)
  simpa only [Fintype.sum_unique,Rat.cast_one,one_mul,Fintype.card_unique,pow_one] using h.2.1

assert_kernel_only measurements_eq
assert_kernel_only weighted_degree
assert_kernel_only joint_coordinates
assert_kernel_only single_coordinate
assert_kernel_only single_reading
end
end TetraStereo.Combinatorics.Universal.Rail
