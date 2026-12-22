import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalFlow

/-! # Second order Taylor bounds on the reversed launch -/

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

variable {F G : X → X} {U V : X → ℝ} {hc : Complete F} {hg : Complete G}
    {A T : X →L[ℝ] X} {N : ℝ → X → X} {q p : ℝ → X} {x z : X}

open Metric

variable {a b u v : ℝ → X} {Q R : X × X → X}

/-- An explicit pure position strip and the strip with one arbitrary slot. -/
def One (n : ℕ) (Q R : X × X → X) : Prop :=
  AtRest (n+1) Q R ∧ Strip n Q R

omit [FiniteDimensional ℝ X] in
theorem One.lower (hj : One n Q R) (hn : r ≤ n) : One r Q R :=
  ⟨fun j hj' => hj.1 j (hj'.trans (by omega)),hj.2.lower hn⟩

omit [FiniteDimensional ℝ X] in
theorem One.symm (hj : One n Q R) : One n R Q :=
  ⟨fun j hj' => (hj.1 j hj').symm,hj.2.symm⟩

omit [FiniteDimensional ℝ X] in
theorem ray_linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    (fun s : ℝ => s • x) =O[𝓝 0] fun s => s := by
  simpa using (show DifferentiableAt ℝ (fun s : ℝ => s • x) 0 by fun_prop).isBigO_sub

omit [FiniteDimensional ℝ X] in
theorem zero_linear {g : X → X} (df : DifferentiableAt ℝ g 0) (hf : g 0 = 0) (x : X) :
    (fun s : ℝ => g (s • x)) =O[𝓝 0] fun s => s := by
  have a := ray_linear x
  simpa only [Function.comp_def,hf,sub_zero] using
    (df.isBigO_sub.comp_tendsto (a.trans_tendsto tendsto_id)).trans
      (show (fun s : ℝ => s • x - 0) =O[𝓝 0] fun s => s by simpa using a)

omit [FiniteDimensional ℝ X] in
theorem one_pure (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R) (hj : One n Q R)
    (ha : a =O[𝓝 0] fun s => s) :
    (fun s => Q (a s,0) - R (a s,0)) =o[𝓝 0] fun s => s^(n+1) := by
  have e := jet_sub_isLittleO (f := fun x => Q (x,0)) (g := fun x => R (x,0))
    (by fun_prop) (by fun_prop) hj.1
  exact (e.comp_tendsto (ha.trans_tendsto tendsto_id)).trans_isBigO (ha.norm_left.pow _)

omit [FiniteDimensional ℝ X] in
theorem one_double (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R) (hj : One n Q R)
    (q0 : Q 0 = 0) (r0 : R 0 = 0) (x : X) :
    (fun s : ℝ => Q (Q (s • x,0),0) - R (R (s • x,0),0)) =o[𝓝 0] fun s => s^(n+1) := by
  let g := fun x => R (x,0)
  have dg : ContDiff ℝ 1 g := by
    have h : ContDiff ℝ 1 R := hr.of_le (by simp)
    unfold g
    fun_prop
  have a := zero_linear (g := fun x => Q (x,0))
    (by have d := (contDiff_infty_iff_fderiv.mp hq).1; fun_prop) q0 x
  have b := zero_linear (dg.differentiable one_ne_zero 0) r0 x
  have t := ((dg.hasStrictFDerivAt one_ne_zero (x := 0)).isBigO_sub.comp_tendsto
    ((a.trans_tendsto tendsto_id).prodMk_nhds (b.trans_tendsto tendsto_id)))
  exact (one_pure hq hr hj a).triangle (t.trans_isLittleO (one_pure hq hr hj (ray_linear x)))

omit [FiniteDimensional ℝ X] in
theorem one_action (hq : ContDiff ℝ ∞ Q) (hr : ContDiff ℝ ∞ R) (hj : Strip n Q R)
    (ha : a =O[𝓝 0] fun s => s) (x : X) :
    (fun s : ℝ => (fderiv ℝ Q (s • x,0)-fderiv ℝ R (s • x,0)) (0,a s))
      =o[𝓝 0] fun s => s^(n+1) := by
  have dq := (contDiff_infty_iff_fderiv.mp hq).2
  have dr := (contDiff_infty_iff_fderiv.mp hr).2
  have e := jet_sub_isLittleO (f := fun x => fderiv ℝ Q (x,0))
    (g := fun x => fderiv ℝ R (x,0)) (by fun_prop) (by fun_prop) hj
  have b := ray_linear x
  have z := (e.comp_tendsto (b.trans_tendsto tendsto_id)).trans_isBigO (b.norm_left.pow _)
  simp only [pow_succ]
  refine IsBigO.trans_isLittleO (IsBigO.of_norm_le ?_) (z.norm_left.mul_isBigO ha.norm_left)
  intro s
  simpa [Prod.norm_def] using
    (fderiv ℝ Q (s • x,0)-fderiv ℝ R (s • x,0)).le_opNorm ((0:X),a s)

theorem taylor (hq : ContDiff ℝ ∞ Q) {a b : ℝ → X × X}
    (ha : Tendsto a (𝓝 0) (𝓝 0)) (hb : Tendsto b (𝓝 0) (𝓝 0))
    (hd : (fun s => b s - a s) =O[𝓝 0] fun s => s^3) :
    (fun s => Q (b s)-Q (a s)-fderiv ℝ Q (a s) (b s-a s)) =o[𝓝 0] fun s => s^5 := by
  obtain ⟨dq,dj⟩ := contDiff_infty_iff_fderiv.mp hq
  have dj' : ContDiff ℝ 1 (fderiv ℝ Q) := dj.of_le (by simp)
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:X × X) 1) dj'.locallyLipschitz.locallyLipschitzOn
  have ht : (fun s => Q (b s)-Q (a s)-fderiv ℝ Q (a s) (b s-a s)) =O[𝓝 0]
      (fun s => ‖b s-a s‖^2) := by
    apply isBigO_iff.mpr
    refine ⟨C,?_⟩
    filter_upwards [ha.eventually (closedBall_mem_nhds _ (by norm_num : (0:ℝ)<1/2)),
      hb.eventually (closedBall_mem_nhds _ (by norm_num : (0:ℝ)<1/2))] with s h1 h2
    rw [dist_zero_right] at h1 h2
    let W := closedBall (a s) ‖b s-a s‖ ∩ closedBall (0:X × X) 1
    have cv : Convex ℝ W := (convex_closedBall _ _).inter (convex_closedBall _ _)
    have x1 : a s ∈ W := ⟨mem_closedBall_self (norm_nonneg _), by
      rw [mem_closedBall,dist_zero_right]; linarith⟩
    have x2 : b s ∈ W := ⟨by rw [mem_closedBall,dist_eq_norm],by
      rw [mem_closedBall,dist_zero_right]; linarith⟩
    rw [Real.norm_of_nonneg (sq_nonneg _),sq,← mul_assoc]
    apply cv.norm_image_sub_le_of_norm_fderiv_le' (fun y _ => dq y) _ x1 x2
    intro y hy
    rw [← dist_eq_norm]
    exact (hC.dist_le_mul y hy.2 _ x1.2).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy.1) C.coe_nonneg)
  apply (ht.trans (hd.norm_left.pow 2)).trans_isLittleO
  simpa only [← pow_mul] using (isLittleO_pow_pow (𝕜 := ℝ) (by decide : 5 < 3*2))

assert_kernel_only one_pure
assert_kernel_only one_double
assert_kernel_only one_action
assert_kernel_only taylor
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
