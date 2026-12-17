import TetraStereo.Combinatorics.UniversalMolJointAxialDecode

/-!
# Coordinates recorded relative to an axis and a transverse reference

The word contains two common scales followed by three scalars per
label. Its decoded positions use one common oriented Cartesian frame.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
open HexagonStrip

structure Word (I K : Type) where
  d : K
  h : K
  a : I → K
  y : I → K
  z : I → K

variable {I : Type}

noncomputable def Word.coords (w : Word I ℝ) (i : I) : V :=
  point w.d w.h (w.a i) (w.y i) (w.z i)

noncomputable def Word.real (w : Word I ℚ) : Word I ℝ :=
  ⟨w.d,w.h,fun i => w.a i,fun i => w.y i,fun i => w.z i⟩

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
