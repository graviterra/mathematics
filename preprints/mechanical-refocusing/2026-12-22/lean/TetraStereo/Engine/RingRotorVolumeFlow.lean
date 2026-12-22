import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorVolumeSplit

/-!
# Conservation of phase volume for complete Newton systems
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}

open MeasureTheory

namespace Complete
variable (hc : Complete F)

def atTime (b : ℝ) (z : X × X) := hc.flow z b

theorem at_zero : hc.atTime 0 = id := funext fun _ => hc.start _

theorem at_add (hf : ContDiff ℝ 1 F) (b c : ℝ) (z : X × X) :
    hc.atTime (b+c) z = hc.atTime c (hc.atTime b z) := by
  have h := hc.actual hf ((hc.run z).shift b) c
  simp only [add_zero,Prod.mk.eta] at h
  exact h.symm

theorem at_reverse (hf : ContDiff ℝ 1 F) (b : ℝ) :
    Function.RightInverse (hc.atTime (-b)) (hc.atTime b) := by
  intro z
  rw [← hc.at_add hf, neg_add_cancel,hc.at_zero]
  rfl

theorem at_nat (hf : ContDiff ℝ 1 F) (b : ℝ) (n : ℕ) :
    (hc.atTime b)^[n] = hc.atTime (n*b) := by
  induction n with
  | zero => simp [at_zero]
  | succ n ih =>
    funext z
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,add_mul,one_mul,hc.at_add hf]

variable [FiniteDimensional ℝ X]

theorem at_continuous (hf : ContDiff ℝ 1 F) (b : ℝ) : Continuous (hc.atTime b) :=
  (hc.continuous hf).comp (show Continuous (fun p : X × X => (b,p)) by fun_prop)

theorem split_limit (hf : ContDiff ℝ 1 F) (b : ℝ) (z : X × X) :
    Tendsto (fun n : ℕ => (Shear.update F (1/n*b))^[n] z) atTop (𝓝 (hc.atTime b z)) := by
  have hh : ContDiff ℝ 1 (Shear.field F b) := by unfold Shear.field Flight.field; fun_prop
  have hg : Continuous (Shear.extra F b) := by
    have hf' := hf.continuous
    unfold Shear.extra
    fun_prop
  let f := fun r => hc.flow z (b*r)
  have hd (t : ℝ) : HasDerivAt f (Shear.field F b (f t)) t :=
    (hc.solves z _).scomp t (show HasDerivAt (fun r => b*r) b t by
      simpa using (hasDerivAt_id' t).const_mul b)
  simpa only [f,mul_zero,mul_one,hc.start,Shear.split] using Shear.converges hh hg hd

variable [MeasurableSpace X] [BorelSpace X]

theorem approximation (hf : ContDiff ℝ 1 F) (b : ℝ) :
    Shear.Approximates volume (hc.atTime b) :=
  ⟨fun n => (Shear.update F (1/n*b))^[n],
    fun n => (Shear.update_preserves hf.continuous.measurable _).iterate n,
    hc.split_limit hf b⟩

/-- The exact Newton flow preserves phase volume. Completeness and
a C¹ acceleration depending only on position suffice. Conservativity
is needed separately to confine the invariant measure. -/
theorem phase_volume (hf : ContDiff ℝ 1 F) (b : ℝ) :
    MeasurePreserving (hc.atTime b) volume volume :=
  (hc.approximation hf b).preserves (hc.approximation hf (-b))
    (hc.at_reverse hf b) (hc.at_continuous hf b).measurable

end Complete


assert_kernel_only Complete.at_zero
assert_kernel_only Complete.at_add
assert_kernel_only Complete.at_reverse
assert_kernel_only Complete.at_nat
assert_kernel_only Complete.at_continuous
assert_kernel_only Complete.split_limit
assert_kernel_only Complete.approximation
assert_kernel_only Complete.phase_volume

end TetraStereo.Engine.RingSaddle.Passage
end
