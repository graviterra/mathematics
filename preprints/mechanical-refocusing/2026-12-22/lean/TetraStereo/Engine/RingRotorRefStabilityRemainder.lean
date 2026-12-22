import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityComplete

/-! # An exact identity through the first omitted coefficient -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {j k : ℕ} {x z : X} {M : Fin n → ι → ℝ}

def lower (J : ι → X →L[ℝ] Y) (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y)
    (n : ℕ) (s : ℝ) (x : X) :=
  ∑ j ∈ Finset.range n, s^(2*(j+1)) • term J j (fun i => mom I e i j) x

theorem expand (he : Valid J I e) (H : X →L[ℝ] X) (n : ℕ) (s : ℝ) (x : X) :
    field I e H (s • x) = near I e H (s • x) + s • lower J I e n s x +
      s^(2*(n+1)+1) • layer I e H (n+1) s x := by
  induction n with
  | zero =>
    rw [layer_init]
    simp only [layer,lower,Finset.range_zero,Finset.sum_empty,smul_zero,add_zero,map_smul,
      smul_add,smul_smul,show 2*(0+1)+1 = 3 by decide]
    rw [show s*s^2 = s^3 by ring]
  | succ n ih =>
    rw [ih,layer_step I e H (n+1) s x,smul_add,smul_smul,← pow_add,
      show 2*(n+1)+1+2 = 2*(n+1+1)+1 by omega]
    have l : layer I e H (n+1) 0 x = term J n (fun i => mom I e i n) x := he.read n x
    rw [l,lower,lower,Finset.sum_range_succ,smul_add,smul_smul,
      pow_succ' s (2*(n+1))]
    abel

def defect (J : ι → X →L[ℝ] Y) (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y)
    (H : X →L[ℝ] X) (n : ℕ) (s : ℝ) (x : X) :=
  layer I e H (n+1) s x + ((‖x‖^2)^(n+1)*clip n (s • x)) • lower J I e n s x

theorem expansion (he : Valid J I e) (hp : near I e H = P) (n : ℕ) (s : ℝ) (x : X) :
    field I e H (s • x) - aux P J n (data I e n) (s • x) =
      s^(2*(n+1)+1) • defect J I e H n s x := by
  have eq : (∑ j : Fin n, term J j.val (data I e n j) (s • x)) = s • lower J I e n s x := by
    rw [lower,← Fin.sum_univ_eq_sum_range,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [term_smul,smul_smul,pow_succ' s (2*(j.val+1))]
    rfl
  have hs : s - clip n (s • x)*s = s^(2*(n+1)+1) * ((‖x‖^2)^(n+1)*clip n (s • x)) := by
    rw [clip,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow,
      pow_succ s (2*(n+1)),pow_mul]
    field_simp
    ring
  rw [expand he,aux,hp,eq,defect,smul_add,smul_smul,smul_smul,← hs,sub_smul]
  abel

theorem smooth_defect (J : ι → X →L[ℝ] Y) (I : ι → Finset ℝ)
    (e : ι → ℝ → Bond X Y) (H : X →L[ℝ] X) (n : ℕ) :
    ContDiff ℝ 1 (Function.uncurry (defect J I e H n)) := by
  unfold Function.uncurry defect
  refine (layer_smooth _ _ _ _).add (ContDiff.smul
    (ContDiff.mul ((contDiff_snd.norm_sq ℝ).pow _)
      (((clip_smooth _).of_le (by simp)).comp (contDiff_fst.smul contDiff_snd))) ?_)
  unfold lower
  apply ContDiff.sum
  intro j _
  exact (contDiff_fst.pow _).smul (((term_smooth J j).of_le
    (by simp)).comp (contDiff_const.prodMk contDiff_snd))

theorem top (he : Valid J I e) (H : X →L[ℝ] X) (j : ℕ) (x : X) :
    defect J I e H j 0 x = term J j (fun i => mom I e i j) x := by
  have hz : lower J I e j 0 x = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [zero_pow (by omega : 2*(k+1) ≠ 0),zero_smul]
  rw [defect,hz,smul_zero,add_zero]
  exact he.read j x

assert_kernel_only expand
assert_kernel_only expansion
assert_kernel_only smooth_defect
assert_kernel_only top
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
