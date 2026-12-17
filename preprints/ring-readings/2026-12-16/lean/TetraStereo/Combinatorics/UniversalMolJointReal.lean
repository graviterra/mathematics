import TetraStereo.Combinatorics.UniversalMolJointFactor

/-!
# Reconstruction from complete axial readings

The axis is free. Its squared length is specified and positive.
The longitudinal readings, transverse dot products and oriented
areas are the only inputs, with no rank hypothesis.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
open HexagonStrip
open scoped InnerProductSpace

variable {I : Type}

def Reads (d : ℝ) (a : I → ℝ) (G H : I → I → ℝ) (u : V) (x : I → V) : Prop :=
  ‖u‖^2 = d ∧ (∀ i, ⟪u,x i⟫_ℝ = a i) ∧
  (∀ i j, g u (x i) (x j) = G i j) ∧ (∀ i j, det u (x i) (x j) = H i j)

variable {d h : ℝ} {G H : I → I → ℝ} {y z : I → ℝ}

theorem Factor.decode (f : Factor d G H h y z) (hd : 0 < d) (a : I → ℝ) :
    Reads d a G H (point d h d 0 0) (Word.coords ⟨d,h,a,y,z⟩) := by
  have hh := f.1
  have length : ‖point d h d 0 0‖^2 = d := by
    rw [← real_inner_self_eq_norm_sq,point_dot hd hh]
    field_simp
    ring
  have along (i : I) : ⟪point d h d 0 0,point d h (a i) (y i) (z i)⟫_ℝ = a i := by
    rw [point_dot hd hh]
    field_simp
    ring
  refine ⟨length,along,?_,?_⟩
  · intro i j
    simp only [Word.coords,g,length,along,point_dot hd hh,(f.2 i j).1]
    field_simp
    ring
  intro i j
  simp only [Word.coords,point_det hd hh,(f.2 i j).2]
  simp [det,Matrix.cons_val_two]
  field_simp

theorem reads_iff (hd : 0 < d) (a : I → ℝ) (G H : I → I → ℝ) :
    (∃ u x, Reads d a G H u x) ↔ Coherent d G H := by
  constructor
  · rintro ⟨u,x,e,_,m,n⟩
    rw [← e,← funext (fun i => funext (m i)),← funext (fun i => funext (n i))]
    exact coherent u x
  intro c
  obtain ⟨h,y,z,f⟩ := c.factor hd
  exact ⟨_,_,f.decode hd a⟩

assert_kernel_only Factor.decode
assert_kernel_only reads_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
