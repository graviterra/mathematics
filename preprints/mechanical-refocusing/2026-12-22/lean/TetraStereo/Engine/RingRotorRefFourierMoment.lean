import TetraStereo.Engine.RingRotorRefFourierCubic

/-!
# The signed moment controlling the transverse signal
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

def alpha (p q : RingData) (n : ℕ) :=
  -(Multi.coeff n * ((p 1).mom n - (q 1).mom n) * 4^(n+1) * 2)

theorem alpha_ne (h : (p 1).mom n ≠ (q 1).mom n) : alpha p q n ≠ 0 := by
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (Multi.coeff_ne n) (sub_ne_zero.mpr h)) (by positivity)) (by norm_num))

theorem zeroth (q : RingData) (i : ZMod 4) : (q i).mom 0 = 1 := by
  simpa [Profile.mom,ScaleMoments.moment] using (q i).total

def N (p : RingData) : ℝ → Positions 4 Y → Positions 4 Y :=
  Multi.layer (nodes p) (atom p) 0 1

theorem N_smooth (p : RingData) : ContDiff ℝ 1 (Function.uncurry (N (Y := Y) p)) :=
  Multi.layer_smooth _ _ _ _

theorem N_cubic (p : RingData) : N (Y := Y) p 0 = forceN 0 (fun _ => 1) := by
  funext x
  change Multi.tail (nodes p) (atom p) 0 0 x = _
  rw [(valid p).read]
  simp only [forceN,moment,zeroth]

theorem N_expand (p : RingData) (s : ℝ) (x : Positions 4 Y) :
    Sharp.force p (s • x) = s • P Y x + s^3 • N p s x := by
  rw [Sharp.force,Multi.layer_init,Multi.layer_step]
  simp only [Multi.layer,zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero,
    near_eq,smul_add,smul_smul,show s*s^2 = s^3 by ring]
  rfl

theorem delta_value (hy : ‖y‖ = 1) (b : Balanced n p q) :
    forceN n (fun i => (p i).mom n - (q i).mom n) (A y) = alpha p q n • B y := by
  let w := fun i => (p i).mom n - (q i).mom n
  have a : w 3 = -w 1 := by
    have e := b 1
    rw [show (-1:ZMod 4) = 3 by decide] at e
    unfold w; linarith
  have t : ‖y - -y‖^2 = 4 := by
    rw [show y - -y = (2:ℝ) • y by module,norm_smul,hy]
    norm_num
  have u : ‖-y - y‖^2 = 4 := by rw [norm_sub_rev,t]
  have h1 : alpha p q n = -(Multi.coeff n * w 1 * 4^(n+1) * 2) := rfl
  change forceN n w (A y) = _
  apply PiLp.ext
  intro i
  rw [forceN_apply]
  rcases sites i with rfl|rfl|rfl|rfl <;>
    simp only [loadN,PiLp.smul_apply,around,a_sites,b_sites,t,u,sub_self,smul_zero,h1,a] <;>
    module

theorem delta_scaled (hy : ‖y‖ = 1) (a : Agree n p q) (b : Balanced n p q) :
    Scaled (2*n+3) (fun s => Sharp.force p (s • A y) - Sharp.force q (s • A y))
      (alpha p q n • B y) := by
  let D := Multi.delta (nodes p) (atom (Y := Y) p) 0 (nodes q) (atom q) 0
  have e (j : ℕ) (hj : j ≤ n) : D j 0 (A y) = 0 := by
    unfold D
    cases j with
    | zero => rw [Multi.delta_linear,near_eq,near_eq,sub_self]
    | succ j =>
      simp only [Multi.delta_read (valid p) (valid q),moment,fun i => a i j (by omega),
        sub_self,mul_zero,zero_mul,zero_smul,Finset.sum_const_zero]
  have h (j : ℕ) (hj : j ≤ n+1) (s : ℝ) :
      Sharp.force p (s • A y) - Sharp.force q (s • A y) = s^(2*j+1) • D j s (A y) := by
    induction j with
    | zero => simpa [Sharp.force,D] using
        Multi.delta_init (nodes p) (atom p) 0 (nodes q) (atom q) 0 s (A y)
    | succ j ih =>
      rw [ih (by omega),show D j s (A y) = D j 0 (A y) + s^2 • D (j+1) s (A y)
        from Multi.delta_step _ _ _ _ _ _ _ _ _,e j (by omega),zero_add,smul_smul,← pow_add]
      rw [show 2*j+1+2 = 2*(j+1)+1 by omega]
  have lim : Continuous (fun s => D (n+1) s (A y)) :=
    (Multi.delta_smooth _ _ _ _ _ _ _).continuous.comp (continuous_id'.prodMk continuous_const)
  have t : D (n+1) 0 (A y) = alpha p q n • B y := by
    unfold D
    rw [Multi.delta_read (valid p) (valid q)]
    simpa only [moment,forceN] using delta_value hy b
  rw [← t,show 2*n+3 = 2*(n+1)+1 by omega]
  apply ((lim.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [h (n+1) le_rfl,inv_smul_smul₀ (pow_ne_zero _ (show s ≠ 0 from hs))]

assert_kernel_only alpha_ne
assert_kernel_only N_expand
assert_kernel_only N_cubic
assert_kernel_only delta_scaled
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
