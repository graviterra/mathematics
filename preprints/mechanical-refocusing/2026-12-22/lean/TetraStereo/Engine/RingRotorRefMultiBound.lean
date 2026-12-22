import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMultiRay

/-! # Contact order from moment equations, including signed sums -/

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
    {I : ι → Finset ℝ} {e : ι → ℝ → Bond X Y} {H : X →L[ℝ] X}
    {K : ι → Finset ℝ} {f : ι → ℝ → Bond X Y} {P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y}


def delta (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (H : X →L[ℝ] X)
    (K : ι → Finset ℝ) (f : ι → ℝ → Bond X Y) (P : X →L[ℝ] X)
    (j : ℕ) (s : ℝ) (x : X) := layer I e H j s x - layer K f P j s x

section
variable (I) (e) (H) (K) (f) (P)

theorem delta_smooth (j : ℕ) :
    ContDiff ℝ 1 (Function.uncurry (delta I e H K f P j)) :=
  (layer_smooth I e H j).sub (layer_smooth K f P j)

theorem delta_init (s : ℝ) (x : X) :
    field I e H (s • x) - field K f P (s • x) = s • delta I e H K f P 0 s x := by
  rw [layer_init,layer_init,delta,smul_sub]

theorem delta_step (j : ℕ) (s : ℝ) (x : X) :
    delta I e H K f P j s x = delta I e H K f P j 0 x + s^2 • delta I e H K f P (j+1) s x := by
  unfold delta
  rw [layer_step I e H j s,layer_step K f P j s,smul_sub]
  abel

theorem delta_linear (x : X) : delta I e H K f P 0 0 x = near I e H x - near K f P x := by
  simp [delta, layer]
end

theorem delta_read (he : Valid J I e) (hf : Valid J K f) (H P : X →L[ℝ] X) (j : ℕ) (x : X) :
    delta I e H K f P (j+1) 0 x =
      ∑ i, (coeff j * (mom I e i j - mom K f i j) * (‖J i x‖^2)^(j+1)) •
        (J i).adjoint (J i x) := by
  simp only [delta,layer,he.read,hf.read,mul_sub,sub_mul,sub_smul,Finset.sum_sub_distrib]


theorem contact {D : ℕ → ℝ → X → X} {F : X → X} (n : ℕ)
    (hd : ∀ j, ContDiff ℝ 1 (Function.uncurry (D j)))
    (hi : ∀ s : ℝ, ∀ x : X, F (s • x) = s • D 0 s x)
    (hs : ∀ j s x, D j s x = D j 0 x + s^2 • D (j+1) s x)
    (hz : ∀ j ≤ n, ∀ x, D j 0 x = 0) :
    F =O[𝓝 0] fun x => ‖x‖^(2*n+3) := by
  have h (j : ℕ) (hj : j ≤ n+1) (s : ℝ) (x : X) :
      F (s • x) = s^(2*j+1) • D j s x := by
    induction j with
    | zero => simpa using hi s x
    | succ j ih =>
      rw [ih (by omega),hs j s x,hz j (by omega),zero_add,smul_smul,← pow_add]
      rw [show 2*j+1+2 = 2*(j+1)+1 by omega]
  rw [show 2*n+3 = 2*(n+1)+1 by omega]
  exact isBigO_of_ray_expansion (hd _).continuous (h _ le_rfl)

theorem isBigO (he : Valid J I e) (hf : Valid J K f)
    (h : near I e H = near K f P) (n : ℕ)
    (hm : ∀ i, ∀ j < n, mom I e i j = mom K f i j) :
    (fun x => field I e H x - field K f P x) =O[𝓝 0] fun x => ‖x‖^(2*n+3) := by
  apply contact n (delta_smooth I e H K f P) (delta_init I e H K f P) (delta_step I e H K f P)
  intro j hj x
  cases j with
  | zero => rw [delta_linear,h,sub_self]
  | succ j => simp [delta_read he hf H P j x, fun i => hm i j (by omega)]


theorem isBigO_add {I' K' : ι → Finset ℝ} {e' f' : ι → ℝ → Bond X Y} {H' P' : X →L[ℝ] X}
    (he : Valid J I e) (hf : Valid J K f) (he' : Valid J I' e') (hf' : Valid J K' f')
    (h : near I e H = near K f P) (h' : near I' e' H' = near K' f' P') (n : ℕ)
    (hm : ∀ i, ∀ j < n, mom I e i j + mom I' e' i j = mom K f i j + mom K' f' i j) :
    (fun x => (field I e H x - field K f P x) + (field I' e' H' x - field K' f' P' x))
      =O[𝓝 0] fun x => ‖x‖^(2*n+3) := by
  apply contact (D := fun j s x => delta I e H K f P j s x + delta I' e' H' K' f' P' j s x) n
  · intro j
    exact (delta_smooth I e H K f P j).add (delta_smooth I' e' H' K' f' P' j)
  · intro s x
    rw [delta_init,delta_init,smul_add]
  · intro j s x
    rw [delta_step I e H K f P j s,delta_step I' e' H' K' f' P' j s,smul_add]
    abel
  · intro j hj x
    cases j with
    | zero => rw [delta_linear,delta_linear,h,h',sub_self,sub_self,zero_add]
    | succ j =>
      rw [delta_read he hf,delta_read he' hf',← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [← add_smul,← add_mul,← mul_add,sub_add_sub_comm,hm i j (by omega),sub_self,
        mul_zero,zero_mul,zero_smul]

assert_kernel_only delta_read
assert_kernel_only isBigO
assert_kernel_only isBigO_add
end TetraStereo.Engine.RingSaddle.Passage.Multi
end

