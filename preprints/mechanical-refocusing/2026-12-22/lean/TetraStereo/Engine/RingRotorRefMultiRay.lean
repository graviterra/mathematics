import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMultiSeries

/-! # Exact scaled force expansion on every ray -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y}


def atom (b : Bond X Y) (j : ℕ) (s : ℝ) (x : X) :=
  ((-1:ℝ)^(j+1) * (seq j).val (s^2 * (‖b.J x‖^2 * (b.a^2)⁻¹)) *
    (weight b * ((b.a^2)⁻¹)^j) * (‖b.J x‖^2)^(j+1)) • b.J.adjoint (b.J x)

theorem atom_smooth (b : Bond X Y) (j : ℕ) :
    ContDiff ℝ 1 (Function.uncurry (atom b j)) := by
  have hJ : ContDiff ℝ 1 (fun z : ℝ × X => b.J z.2) := b.J.contDiff.comp contDiff_snd
  have hn := hJ.norm_sq ℝ
  have hs := (seq j).property.smooth ((contDiff_fst.pow 2).mul
    (hn.mul (contDiff_const (c := (b.a^2)⁻¹)))) (fun z => by positivity)
  exact (((contDiff_const.mul hs).mul contDiff_const).mul (hn.pow _)).smul
    (b.J.adjoint.contDiff.comp hJ)

theorem atom_init (b : Bond X Y) (s : ℝ) (x : X) :
    atom b 0 s x = -b.remainder s x := by
  have ha := b.ha
  have hr := b.positive (s • x)
  have eq : Real.sqrt (1+s^2*(‖b.J x‖^2*(b.a^2)⁻¹)) = b.r (s • x)/b.a := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_pos hr ha).le).mp
    rw [Real.sq_sqrt (by positivity),div_pow,b.length_sq,map_smul,norm_smul,
      mul_pow,Real.norm_eq_abs,sq_abs]
    field_simp
    ring
  have hn : 0 < 1 + b.r (s • x)/b.a := by positivity
  simp only [atom, seq, y, h, eq, Bond.remainder, weight, ← neg_smul]
  congr 1
  field_simp
  ring

theorem atom_step (b : Bond X Y) (j : ℕ) (s : ℝ) (x : X) :
    atom b j s x = atom b j 0 x + s^2 • atom b (j+1) s x := by
  simp only [atom,zero_pow (by decide : 2 ≠ 0),zero_mul,smul_smul,← add_smul]
  congr 1
  rw [seq_step j _ (by positivity)]
  simp only [pow_succ]
  ring

def tail (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (j : ℕ) (s : ℝ) (x : X) :=
  ∑ i, ∑ u ∈ I i, atom (e i u) j s x

def layer (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (H : X →L[ℝ] X) :
    ℕ → ℝ → X → X
| 0, s, x => near I e H x + s^2 • tail I e 0 s x
| j+1, s, x => tail I e j s x


theorem layer_smooth (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (H : X →L[ℝ] X)
    (j : ℕ) : ContDiff ℝ 1 (Function.uncurry (layer I e H j)) := by
  have ht (n : ℕ) : ContDiff ℝ 1 (Function.uncurry (tail I e n)) :=
    ContDiff.sum fun i _ => ContDiff.sum fun u _ => atom_smooth (e i u) n
  cases j with
  | zero =>
    exact ((near I e H).contDiff.comp contDiff_snd).add
      ((contDiff_fst.pow 2).smul (ht 0))
  | succ n => exact ht n

theorem layer_init (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (H : X →L[ℝ] X)
    (s : ℝ) (x : X) : field I e H (s • x) = s • layer I e H 0 s x := by
  unfold field
  rw [(mixed_cubic _ _ _).expands]
  simp only [layer,near,tail,atom_init, Finset.sum_neg_distrib, cubicPart, Finset.sum_sigma,
    smul_add,smul_neg,smul_smul,sub_eq_add_neg,show s*s^2 = s^3 by ring]

theorem layer_step (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (H : X →L[ℝ] X)
    (j : ℕ) (s : ℝ) (x : X) :
    layer I e H j s x = layer I e H j 0 x + s^2 • layer I e H (j+1) s x := by
  cases j with
  | zero => simp [layer]
  | succ j =>
    simp only [layer,tail,Finset.smul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => atom_step _ _ _ _

theorem Valid.read (a : Valid J I e) (j : ℕ) (x : X) :
    tail I e j 0 x = ∑ i, (coeff j * mom I e i j * (‖J i x‖^2)^(j+1)) •
      (J i).adjoint (J i x) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mom,ScaleMoments.moment,Finset.mul_sum,Finset.sum_mul,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [atom, (a i u hu).1,(a i u hu).2,zero_pow (by decide : 2 ≠ 0),zero_mul,coeff]

assert_kernel_only layer_smooth
assert_kernel_only layer_init
assert_kernel_only layer_step
assert_kernel_only Valid.read
end TetraStereo.Engine.RingSaddle.Passage.Multi
end

