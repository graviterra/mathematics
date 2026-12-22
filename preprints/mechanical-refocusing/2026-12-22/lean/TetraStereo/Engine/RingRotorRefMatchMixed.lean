import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMatchSigns

/-!
# Static comparison of two harmonic backgrounds with smooth positive-rest bonds

For a common list of nonlinear bonds the entire criterion reduces to
spectral subspaces of the backgrounds and the range of their difference.
The more general result permits different lists and bond spaces.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {L : Set ℝ} {h : ℝ}

theorem resonance_add_detector {d : X} {k : ℝ} :
    Resonance (A+T) T L d k ↔ Resonance A T L d k := by
  constructor
  · intro u
    have eq := u.mode
    rw [ContinuousLinearMap.add_apply,u.dark,add_zero] at eq
    exact {u with mode := eq}
  · intro u
    exact {u with mode := by rw [ContinuousLinearMap.add_apply,u.dark,add_zero,u.mode]}

theorem resonantSpace_add_detector :
    resonantSpace (A+T) T L = resonantSpace A T L := by
  simp only [resonantSpace,resonance_add_detector]

theorem flipSpace_add_detector : flipSpace (A+T) T L = flipSpace A T L := by
  simp only [flipSpace,resonance_add_detector]

variable [FiniteDimensional ℝ X] {ι κ Y Z : Type}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (s : Finset ι) (e : ι → Bond X Y) (H : X →L[ℝ] X)
  (t : Finset κ) (f : κ → Bond X Z) (K : X →L[ℝ] X)

def bondResponse (x : X) :=
  ∑ i ∈ s, ((e i).k*(e i).rest / (e i).r x) • (e i).J.adjoint ((e i).J x)

theorem mixed_residual :
    mixed s e H - (⇑(H + detector s e)) = bondResponse s e := by
  funext x
  simp only [Pi.sub_apply,mixed,ContinuousLinearMap.add_apply,add_sub_add_left_eq_sub,
    detector,ContinuousLinearMap.sum_apply,Finset.sum_apply,Bond.force,
    Finset.sum_add_distrib,add_sub_cancel_left,bondResponse]

/-- The two nonlinear bond lists may be unrelated. -/
theorem mixed_spaces_iff (hh : H.toLinearMap.IsSymmetric) (hk : K.toLinearMap.IsSymmetric)
    (hl : h ∈ closure L) (hn : h ≠ 0) :
    observation (mixed s e H) L = observation (mixed t f K) L ↔
      resonantSpace H (detector s e) L = resonantSpace K (detector t f) L ∧
      flipSpace H (detector s e) L = flipSpace K (detector t f) L ∧
      bondResponse s e = bondResponse t f ∧
      ∀ x, (H + detector s e) x - (K + detector t f) x ∈ resonantSpace H (detector s e) L := by
  rw [(mixed_split s e H hh).spaces_iff (mixed_split t f K hk) hl hn,
    resonantSpace_add_detector,resonantSpace_add_detector,
    flipSpace_add_detector,flipSpace_add_detector,mixed_residual,mixed_residual]

/-- With fixed positive-rest bonds the test involves only linear maps,
subspaces and the survey schedule. -/
theorem fixed_bonds_iff (hh : H.toLinearMap.IsSymmetric) (hk : K.toLinearMap.IsSymmetric)
    (hl : h ∈ closure L) (hn : h ≠ 0) :
    observation (mixed s e H) L = observation (mixed s e K) L ↔
      resonantSpace H (detector s e) L = resonantSpace K (detector s e) L ∧
      flipSpace H (detector s e) L = flipSpace K (detector s e) L ∧
      ∀ x, H x - K x ∈ resonantSpace H (detector s e) L := by
  simp only [mixed_spaces_iff s e H s e K hh hk hl hn,ContinuousLinearMap.add_apply,
    add_sub_add_right_eq_sub,eq_self,true_and]

assert_kernel_only resonance_add_detector
assert_kernel_only resonantSpace_add_detector
assert_kernel_only flipSpace_add_detector
assert_kernel_only bondResponse
assert_kernel_only mixed_residual
assert_kernel_only mixed_spaces_iff
assert_kernel_only fixed_bonds_iff

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
