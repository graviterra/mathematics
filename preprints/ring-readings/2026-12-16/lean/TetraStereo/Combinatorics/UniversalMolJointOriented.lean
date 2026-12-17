import TetraStereo.Combinatorics.UniversalMolJointWeighted
import TetraStereo.Combinatorics.UniversalMolJointField
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# One algebraic scalar generates every oriented invariant

A single choice of weights, signed volume and axial word works
simultaneously for every coefficient field. Coordinates of the input
can be transcendental. Only their squared distances need be algebraic.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
open HexagonStrip Lens.Transport
open IntermediateField

variable {I : Type}

open HexagonCage Axis
noncomputable section

def sqTable (p : I → V) (i j : I) := ‖p i-p j‖^2

def OrientedData (p : I → V) (F : IntermediateField ℚ ℝ) :=
  (∀ i j, sqTable p i j ∈ F) ∧ (∀ o i j l, volumeAt o p i j l ∈ F)

def Marked (p : I → V) (v : ℝ) := v = 0 ∨ ∃ o i j l, v = volumeAt o p i j l

variable [Fintype I]

theorem oriented (p : I → V) (inj : Function.Injective p)
    (alg : ∀ i j, IsAlgebraic ℚ (sqTable p i j)) :
    ∃ (v : ℝ) (w : I → ℕ), Marked p v ∧ (∀ i, 0 < w i) ∧
      IsAlgebraic ℚ (v + pool (sqTable p) w) ∧
      ∀ F : IntermediateField ℚ ℝ, v + pool (sqTable p) w ∈ F ↔ OrientedData p F := by
  obtain ⟨v,m,vol⟩ := one_volume p
  let A := algebraicClosure ℚ ℝ
  have h (i j) : sqTable p i j ∈ A := mem_algebraicClosure_iff.mpr (alg i j)
  have av : IsAlgebraic ℚ v := IsAlgebraic.of_pow (by decide : 0 < 2)
    (mem_algebraicClosure_iff.mp (vol A h).1)
  obtain ⟨w,pos,gen⟩ := weighted 3 (sqTable p) ⟨p,inj,fun _ _ => rfl⟩ alg v av
  refine ⟨v,w,m,pos,mem_algebraicClosure_iff.mp
    ((gen A).mpr ⟨mem_algebraicClosure_iff.mpr av,h⟩),fun F => ?_⟩
  rw [gen]
  exact ⟨fun ⟨hv,d⟩ => ⟨d,(vol F d).2.mp hv⟩,fun ⟨d,t⟩ => ⟨(vol F d).2.mpr t,d⟩⟩

theorem single_scalar (p : I → V) (inj : Function.Injective p)
    (alg : ∀ i j, IsAlgebraic ℚ (sqTable p i j)) :
    ∃ (v : ℝ) (w : I → ℕ) (b : Word I ℝ), Marked p v ∧ (∀ i, 0 < w i) ∧
      0 < b.d ∧ 0 < b.h ∧ Proper p b.coords ∧
      IsAlgebraic ℚ (v + pool (sqTable p) w) ∧
      ∀ F : IntermediateField ℚ ℝ, v + pool (sqTable p) w ∈ F ↔ Written F b := by
  obtain ⟨v,w,m,pos,ha,h⟩ := oriented p inj alg
  obtain ⟨b,hd,hh,pr,e⟩ := universal_word p
  exact ⟨v,w,b,m,pos,hd,hh,pr,ha,fun F => (h F).trans (e F).symm⟩

end

assert_kernel_only oriented
assert_kernel_only single_scalar
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
