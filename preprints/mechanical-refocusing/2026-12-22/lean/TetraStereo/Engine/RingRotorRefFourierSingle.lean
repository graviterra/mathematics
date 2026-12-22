import TetraStereo.Engine.RingRotorRefFourierExact

/-!
# The original reflected single-scale pair
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

open Endpoint Refocus MassCycle MassCycle.Square Sharp

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {y : Y} {p q : RingData} {r n : ℕ}

theorem coeff1 : Multi.coeff 1 = 3/8 := by
  let f := fun s : ℝ => (Multi.seq 1).val (s^2)
  let g := fun s : ℝ => Multi.y (s^2) * Multi.h (s^2)^2 + (1/2:ℝ) * Multi.h (s^2)^2
  have a : Continuous f :=
    ((Multi.seq 1).property.smooth (g := fun z : ℝ × ℝ => z.1^2) (by fun_prop)
      (fun _ => by positivity)).continuous.comp (continuous_id'.prodMk (continuous_const (y := 0)))
  have b : Continuous g := by
    have c : Continuous (fun s : ℝ => Real.sqrt (1+s^2)) := by fun_prop
    have u : Continuous (fun s : ℝ => Multi.y (s^2)) := c.inv₀ (fun s => by positivity)
    have v : Continuous (fun s : ℝ => Multi.h (s^2)) :=
      Continuous.inv₀ (f := fun s : ℝ => 1 + Real.sqrt (1+s^2))
        (continuous_const.add c) (fun s => by positivity)
    exact (u.mul (v.pow 2)).add (continuous_const.mul (v.pow 2))
  have eq : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have e := Multi.seq_step 0 (s^2) (by positivity)
    change Multi.y (s^2)*Multi.h (s^2) =
        Multi.y 0*Multi.h 0-s^2*f s at e
    have t : 0 < Real.sqrt (1+s^2) := by positivity
    have i := Real.sq_sqrt (by positivity : 0 ≤ 1+s^2)
    apply mul_left_cancel₀ (pow_ne_zero 2 (show s ≠ 0 from hs))
    rw [show s^2 * f s = Multi.y 0 * Multi.h 0 - Multi.y (s^2)*Multi.h (s^2) by linarith only [e]]
    simp only [g,Multi.y,Multi.h,add_zero,Real.sqrt_one,inv_one]
    have d (x t : ℝ) (hx : 0 < x) (hi : x^2 = 1+t) :
        1⁻¹ * (1+1)⁻¹ - x⁻¹ * (1+x)⁻¹ =
        t*(x⁻¹ * ((1+x)⁻¹)^2 + 1/2*((1+x)⁻¹)^2) := by
      rw [show t = x^2-1 by linarith]
      field_simp
      ring
    simpa only [inv_one] using d _ _ t i
  have e := tendsto_nhds_unique ((a.tendsto 0).mono_left nhdsWithin_le_nhds)
    (((b.tendsto 0).mono_left nhdsWithin_le_nhds).congr' eq.symm)
  norm_num [f,g,Multi.y,Multi.h] at e
  norm_num [Multi.coeff,e]

def single (c i : ZMod 4) : Profile where
  nodes := {((Exchange.a c i)^2)⁻¹}
  mass _ := 1
  pos := by simp only [Finset.mem_singleton]; rintro _ rfl; have := Exchange.a_pos c i; positivity
  positive := by simp
  total := by simp

theorem single_mom (c i : ZMod 4) (n : ℕ) :
    (single c i).mom n = ((Exchange.a c i ^ 2)⁻¹)^n := by
  simp [Profile.mom,single,ScaleMoments.moment]

theorem single_agree (c : ZMod 4) : Agree 1 (single c) (single (-c)) := by
  intro i j hj
  have : j = 0 := by omega
  rw [this,zeroth,zeroth]

theorem single_balanced (c : ZMod 4) : Balanced 1 (single c) (single (-c)) := by
  intro i
  have e (j : ZMod 4) : Exchange.a (-c) (-j) = Exchange.a c j := by simp [Exchange.a]
  simp only [single_mom,e,show Exchange.a (-c) i = Exchange.a c (-i) by simpa using e (-i)]
  ring

theorem alpha_nine : alpha (single 1) (single (-1)) 1 = 9 := by
  norm_num [alpha,single_mom,coeff1,Exchange.a,show (1:ZMod 4) ≠ -1 by decide]

assert_kernel_only coeff1
assert_kernel_only alpha_nine

omit [FiniteDimensional ℝ Y] in
theorem single_atom (c i : ZMod 4) :
    atom (single c) i ((Exchange.a c i^2)⁻¹) = Exchange.spring (Y := Y) c i := by
  have a := Exchange.a_pos c i
  have h : radius ((Exchange.a c i^2)⁻¹) = Exchange.a c i := by
    rw [radius,if_pos (by positivity),inv_inv,Real.sqrt_sq a.le]
  have l : amount (single c i) ((Exchange.a c i^2)⁻¹) = 1 := by simp [amount,single]
  simp only [atom,Exchange.spring,Stretch.bond,if_pos (Exchange.active c i),stiff,h,l,one_mul]
  rfl

theorem single_force (c : ZMod 4) : Sharp.force (Y := Y) (single c) = Exchange.force c := by
  funext x
  rw [Exchange.representation]
  simp only [Sharp.force,Multi.field,mixed,Finset.sum_apply,Finset.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : nodes (single c) i = {((Exchange.a c i)^2)⁻¹} := rfl
  rw [h,Finset.sum_singleton,single_atom]

theorem single_return (c : ZMod 4) :
    (spec (Y := Y) (single c)).atTime (2*π) = (Exchange.spec c).atTime (2*π) := by
  have h (F G : Positions 4 Y → Positions 4 Y) (hf : Complete F) (hg : Complete G)
      (e : F = G) : hf.atTime (2*π) = hg.atTime (2*π) := by
    subst G; rfl
  exact h _ _ _ _ (single_force c)

theorem original (hy : ‖y‖ = 1) :
    Reading ((Exchange.spec 1).atTime (2*π)) ((Exchange.spec (-1)).atTime (2*π))
      (A y) (obs y) 2 9 := by
  have l := observable hy (single_agree 1) (single_balanced 1)
  rw [alpha_nine,single_return,single_return] at l
  exact l

assert_kernel_only single_return
assert_kernel_only original
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
