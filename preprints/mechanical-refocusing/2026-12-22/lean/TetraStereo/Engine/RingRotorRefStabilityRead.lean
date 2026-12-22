import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityFlow
import TetraStereo.Engine.RingRotorRefFourierLeading

/-! # Taylor coefficients of the measured scalar differential -/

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

theorem take_coeff {f g : ℝ → ℝ} {c : ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) (hn : 0 < n)
    (lim : Fourier.Scaled n (fun s => f s - g s) c) :
    iteratedDeriv n f 0 / n.factorial - iteratedDeriv n g 0 / n.factorial = c := by
  let F := fun s => f s - g s
  have ha : AnalyticOnNhd ℝ F univ := hf.sub hg
  have z := Fourier.scale_drop (n := 0) (k := n) (by simpa using lim :
    Fourier.Scaled (0+n) F c) hn
  simp only [Fourier.Scaled,pow_zero,inv_one,one_smul] at z
  have F0 := tendsto_nhds_unique
    (((ha.continuousOn.continuousAt (univ_mem : univ ∈ 𝓝 (0:ℝ))).tendsto).mono_left
      nhdsWithin_le_nhds) z
  obtain ⟨C,d⟩ := (Fourier.scaled_bound lim).bound
  have big : F =O[𝓝 0] fun x => ‖x‖^n := by
    have a : IsBigOWith C (𝓝[≠] 0) F (fun s => s^n) := isBigOWith_iff.mpr d
    have b := a.insert (by simp [F0,zero_pow hn.ne'])
    simpa [insert_eq,union_comm,norm_pow] using b.isBigO.norm_right
  obtain ⟨U,u⟩ := Fourier.leading ha big
  have uc : U 1 = c := tendsto_nhds_unique (by simpa using u.ray 1 :
    Fourier.Scaled n F (U 1)) lim
  have ue : U = fun s => s^n * c := by
    funext s
    simpa [uc] using u.hom s 1
  have der : iteratedDeriv n F 0 = iteratedDeriv n U 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,u.jet _ le_rfl]
  have df : ContDiff ℝ n f := hf.contDiff
  have dg : ContDiff ℝ n g := hg.contDiff
  rw [← sub_div,← iteratedDeriv_fun_sub df.contDiffAt dg.contDiffAt,der,ue,
    iteratedDeriv_mul_const_field,iteratedDeriv_fun_pow_zero,if_pos rfl,mul_comm,
    mul_div_cancel_right₀ _ (by positivity)]

def signal {F : X → X} (c : Complete F) (h : ℝ) (x z : X) (v : X × X) (s : ℝ) :=
  ⟪z,fderiv ℝ (posMap c h) (s • x,0) v⟫_ℝ

def read {F : X → X} (c : Complete F) (h : ℝ) (x z : X) (v : X × X) (n : ℕ) :=
  iteratedDeriv n (signal c h x z v) 0 / n.factorial

assert_kernel_only take_coeff
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
