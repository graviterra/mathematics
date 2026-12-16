import TetraStereo.Combinatorics.UniversalPoseRelaxRead

/-! # Rational coordinates for the arc from (2,1) to (2,-1)

A grid of n equal half-angle parameter steps runs from 0 to -1/2.
The vector lengths are all √5. The dot cutoff is five times w n.
-/
namespace TetraStereo.Combinatorics.Universal.Pose.Grid
noncomputable section

def X (p : ℝ) : ℝ := (2*(1-p^2)-2*p)/(1+p^2)
def Y (p : ℝ) : ℝ := ((1-p^2)+4*p)/(1+p^2)
def Arc (p : ℝ) : Prop := -(1/2:ℝ) ≤ p ∧ p ≤ 0

def D (n : ℕ) : ℝ := 1/(2*(n:ℝ))
def node (n i : ℕ) : ℝ := -(i:ℝ)*D n
def w (n : ℕ) : ℝ := 1-D n^2

end
end TetraStereo.Combinatorics.Universal.Pose.Grid
