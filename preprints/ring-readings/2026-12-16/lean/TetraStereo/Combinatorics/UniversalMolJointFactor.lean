import TetraStereo.Combinatorics.UniversalMolJointWord

/-!
# An exact test on triples of oriented axial readings

All quantifiers allow repeated indices. The all-zero transverse case
needs no pivot. Otherwise one nonzero diagonal supplies a single row
from which the whole pair of tables is reconstructed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
open HexagonStrip
open scoped InnerProductSpace

variable {I : Type}

structure Coherent (d : ℝ) (G H : I → I → ℝ) : Prop where
  symm : ∀ i j, G i j = G j i
  skew : ∀ i j, H i j = -H j i
  diag : ∀ i, 0 ≤ G i i
  re : ∀ i j k, G i j * G j k - d * H i j * H j k = G j j * G i k
  im : ∀ i j k, H i j * G j k + G i j * H j k = G j j * H i k

theorem coherent (u : V) (p : I → V) :
    Coherent (‖u‖^2) (fun i j => g u (p i) (p j)) (fun i j => det u (p i) (p j)) where
  symm i j := by unfold g; rw [real_inner_comm (p i) (p j),mul_comm ⟪u,p i⟫_ℝ]
  skew i j := by unfold det; ring
  diag i := g_diag _ _
  re _ _ _ := real_product _ _ _ _
  im _ _ _ := imag_product _ _ _ _

variable {d : ℝ} {G H : I → I → ℝ}

theorem Coherent.modulus (c : Coherent d G H) (i j : I) :
    G i j ^ 2 + d * H i j ^ 2 = G i i * G j j := by
  have t := c.re i j i
  rw [c.symm j i,c.skew j i] at t
  linarith only [t]

theorem Coherent.flat (c : Coherent d G H) (hd : 0 < d) (i j : I) (hi : G i i = 0) :
    G i j = 0 ∧ H i j = 0 := by
  have e := c.modulus i j
  rw [hi,zero_mul] at e
  have h : H i j = 0 := by
    by_contra h
    linarith only [e,sq_nonneg (G i j),mul_pos hd (sq_pos_of_ne_zero h)]
  rw [h] at e
  exact ⟨by nlinarith only [e],h⟩

def Factor (d : ℝ) (G H : I → I → ℝ) (h : ℝ) (y z : I → ℝ) :=
  0 < h ∧ ∀ i j, G i j = (y i * y j + d * z i * z j)/h ∧
    H i j = (y i * z j - z i * y j)/h

theorem Coherent.row (c : Coherent d G H) (t : I) (ht : 0 < G t t) :
    Factor d G H (G t t) (G t) (H t) := by
  refine ⟨ht,fun i j => ?_⟩
  have a := c.re i t j
  have b := c.im i t j
  rw [c.symm i t,c.skew i t] at a b
  constructor <;> apply (eq_div_iff ht.ne').mpr
  · linarith only [a]
  linarith only [b]

theorem Coherent.factor (c : Coherent d G H) (hd : 0 < d) :
    ∃ h y z, Factor d G H h y z := by
  by_cases e : ∃ i, 0 < G i i
  · obtain ⟨i,hi⟩ := e
    exact ⟨_,_,_,c.row i hi⟩
  push Not at e
  refine ⟨1,fun _ => 0,fun _ => 0,one_pos,fun i j => ?_⟩
  simpa using c.flat hd i j (le_antisymm (e i) (c.diag i))

assert_kernel_only coherent
assert_kernel_only Coherent.modulus
assert_kernel_only Coherent.flat
assert_kernel_only Coherent.row
assert_kernel_only Coherent.factor
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
