import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalEntries

/-! # One arbitrary input and the exact signed response of a pair of linear modes -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

/-- Equality along the position axis of the differential through order n.
This uses position derivatives of total order at most n+1 with zero or one
velocity input. The launch value itself is fixed at the equilibrium. -/
def Strip (n : ℕ) (Q R : X × X → X) : Prop :=
  AtRest n (fderiv ℝ Q) (fderiv ℝ R)

omit [FiniteDimensional ℝ X] in
theorem Strip.lower {Q R : X × X → X} (h : Strip n Q R) (hr : r ≤ n) :
    Strip r Q R := fun k hk => h k (hk.trans hr)

omit [FiniteDimensional ℝ X] in
theorem Strip.symm {Q R : X × X → X} (h : Strip n Q R) : Strip n R Q :=
  fun k hk => (h k hk).symm

theorem remainder (he : Valid J I e) (hf : Valid J K f)
    (cn : near I e H = near K f P) (j : ℕ)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k) (s : ℝ) (x : X) :
    field I e H (s • x) - field K f P (s • x) =
      s^(2*(j+1)+1) • delta I e H K f P (j+1) s x := by
  induction j with
  | zero =>
    rw [delta_init,delta_step I e H K f P 0 s x,delta_linear,cn,sub_self,zero_add,
      smul_smul,show 2*(0+1)+1 = 3 by decide,pow_succ' s 2]
  | succ j ih =>
    have dz : delta I e H K f P (j+1) 0 x = 0 := by
      simp [delta_read he hf,lo j (Nat.lt_succ_self _)]
    rw [ih (fun k hk => lo k (by omega)),delta_step I e H K f P (j+1) s x,dz,zero_add,
      smul_smul,← pow_add,show 2*(j+1)+1+2 = 2*(j+1+1)+1 by omega]

theorem test (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0) (j : ℕ)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (hj : Strip (2*(j+1)) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|))
    (x z : X) (l w : ℝ) (ex : near I e H x = l • x) (ez : near I e H z = w • z) :
    ∑ i, coeff j * (mom I e i j - mom K f i j) * entry j (J i) x z = 0 := by
  have a := splitField I e H hh
  have b := splitField K f P hp
  have af := mixed_analytic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have ag := mixed_analytic (Finset.univ.sigma K) (fun p => f p.1 p.2) P
  have c := mixed_cubic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have g := mixed_cubic (Finset.univ.sigma K) (fun p => f p.1 p.2) P
  obtain ⟨S,C,S0,C0,aS⟩ := linear_response (w • ContinuousLinearMap.id ℝ ℝ) (1:ℝ)
  obtain ⟨R,B,R0,B0,aR⟩ := linear_response (l • ContinuousLinearMap.id ℝ ℝ) (1:ℝ)
  have eqx : fderiv ℝ (field K f P) 0 x = l • x := by
    rw [← ex,cn]
    exact DFunLike.congr_fun (g.derivative b.regular) x
  have eqz : fderiv ℝ (field I e H) 0 z = w • z :=
    (DFunLike.congr_fun (c.derivative a.regular) z).trans ez
  have eqg : fderiv ℝ (field K f P) 0 z = w • z := by
    rw [← ez,cn]
    exact DFunLike.congr_fun (g.derivative b.regular) z
  obtain ⟨hi,lim⟩ := Radial.cross_limit a b.complete af ag c.still g.still hn
    (even_two_mul (j+1)) (by omega) (delta_smooth I e H K f P (j+1))
    (remainder he hf cn j lo) (delta_homogeneous he hf H P j)
    x z l w eqx eqz eqg aS S0 C0 aR R0 B0
  let v := (S |h| • z,(-C |h|) • z)
  have lin : Continuous (fun J : X × X →L[ℝ] X => ⟪z,J v⟫_ℝ) :=
    continuous_const.inner (continuous_id'.clm_apply continuous_const)
  have da := (contDiff_infty_iff_fderiv.mp
    (show ContDiff ℝ ∞ (posMap a.complete |h|) from (posMap_analytic _ af _).contDiff)).2
  have db := (contDiff_infty_iff_fderiv.mp
    (show ContDiff ℝ ∞ (posMap b.complete |h|) from (posMap_analytic _ ag _).contDiff)).2
  have zero := (lin.tendsto 0).comp (AtRest.ray hj da db x)
  simp only [ContinuousLinearMap.zero_apply,inner_zero_right] at zero
  have e0 := (mul_eq_zero.mp (tendsto_nhds_unique lim zero)).resolve_left hi.ne'
  rw [delta_entry he hf] at e0
  exact e0

theorem moments (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0)
    (rank : ∀ j < n, RankAt J (near I e H) j)
    (hj : Strip (2*n) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|)) :
    ∀ j < n, ∀ i, mom I e i j = mom K f i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro lt i
    have a := rank j lt (fun k => coeff j * (mom I e k j - mom K f k j))
      (test he hf hh hp cn hn j (fun k hk => ih k hk (by omega)) (hj.lower (by omega))) i
    exact sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (coeff_ne j))

assert_kernel_only remainder
assert_kernel_only test
assert_kernel_only moments
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
