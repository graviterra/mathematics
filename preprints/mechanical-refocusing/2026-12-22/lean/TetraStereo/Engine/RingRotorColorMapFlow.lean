import TetraStereo.Engine.RingRotorFlight
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Complete Newton trajectories for bounded smooth accelerations

On a prescribed interval of radius R, use phase coordinates (q, 2 R v).
In the product sup norm this makes the velocity term small enough to
apply Picard–Lindelöf directly on the whole interval. Uniqueness on compact
subintervals identifies the resulting trajectories on overlaps.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped NNReal Topology
namespace TetraStereo.Engine.RingSaddle.Flight

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {A : X → X} {B : ℝ}

/-- The Newton vector field in position and velocity coordinates. -/
def field (A : X → X) (z : X × X) : X × X := (z.2, A z.1)

private theorem span_solution (ha : ContDiff ℝ 1 A) (hb : ∀ x, ‖A x‖ ≤ B)
    (x u : X) {R : ℝ} (hr : 0 < R) :
    ∃ f : ℝ → X × X, f 0 = (x,u) ∧
      ∀ t ∈ Ioo (-R) R, HasDerivAt f (field A (f t)) t := by
  let k := 2 * R
  have pk : 0 < k := by unfold k; positivity
  let L : ℝ≥0 := ⟨max (2 * ‖u‖) (k * B), (by positivity : 0 ≤ 2 * ‖u‖).trans
    (le_max_left _ _)⟩
  let a : ℝ≥0 := ⟨R * L, by positivity⟩
  let c := (x, k • u)
  let G : X × X → X × X := fun y => (k⁻¹ • y.2, k • A y.1)
  have smooth : ContDiff ℝ 1 G :=
    (contDiff_snd.const_smul k⁻¹).prodMk ((ha.comp contDiff_fst).const_smul k)
  obtain ⟨K, hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall c (a : ℝ)) smooth.locallyLipschitz.locallyLipschitzOn
  let t₀ : Icc (-R) R := ⟨0, neg_nonpos.mpr hr.le, hr.le⟩
  have picard : IsPicardLindelof (fun _ => G) t₀ c a 0 L K := by
    refine IsPicardLindelof.of_time_independent ?_ hl ?_
    · intro z hz
      rw [mem_closedBall,dist_eq_norm,Prod.norm_def] at hz
      have hs : ‖z.2 - k • u‖ ≤ R * L := (max_le_iff.mp hz).2
      change max ‖k⁻¹ • z.2‖ ‖k • A z.1‖ ≤ L
      apply max_le
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pk),← div_eq_inv_mul,
          div_le_iff₀ pk]
        have hu : 2 * ‖u‖ ≤ L := le_max_left _ _
        refine (norm_le_norm_sub_add z.2 (k • u)).trans ?_
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos pk]
        unfold k at *
        linarith only [hs,mul_le_mul_of_nonneg_left hu hr.le]
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos pk]
        exact (mul_le_mul_of_nonneg_left (hb _) pk.le).trans (le_max_right _ _)
    · simp [t₀,a,mul_comm]
  obtain ⟨γ,init,der⟩ := picard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change γ 0 = (x,k • u) at init
  refine ⟨fun t => ((γ t).1,k⁻¹ • (γ t).2),by simp [init,inv_smul_smul₀ pk.ne'],?_⟩
  intro t ht
  have d := (der t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have dq : HasDerivAt (fun s => (γ s).1) (k⁻¹ • (γ t).2) t :=
    (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t d
  have dv : HasDerivAt (fun s => (γ s).2) (k • A (γ t).1) t :=
    (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t d
  exact dq.prodMk (by simpa only [inv_smul_smul₀ pk.ne'] using dv.const_smul k⁻¹)

private theorem agree_at {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Y → Y} {f g : ℝ → Y} {t : ℝ} (hs : ContDiff ℝ 1 G)
    (hf : ∀ s ∈ Icc (-|t|) |t|, HasDerivAt f (G (f s)) s)
    (hg : ∀ s ∈ Icc (-|t|) |t|, HasDerivAt g (G (g s)) s)
    (h : f 0 = g 0) : f t = g t := by
  by_cases ht : t = 0
  · exact ht ▸ h
  have pt := abs_pos.mpr ht
  have cf := HasDerivAt.continuousOn hf
  have cg := HasDerivAt.continuousOn hg
  obtain ⟨K,hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg))
    hs.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => G)
    (s := fun _ => f '' Icc (-|t|) |t| ∪ g '' Icc (-|t|) |t|)
    (fun _ _ => hl) ⟨neg_lt_zero.mpr pt,pt⟩
    cf (fun s h => hf s (Ioo_subset_Icc_self h))
    (fun s h => Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self h)))
    cg (fun s h => hg s (Ioo_subset_Icc_self h))
    (fun s h => Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self h)))
    h ⟨neg_abs_le t,le_abs_self t⟩

/-- Global existence and uniqueness, including negative times. -/
theorem complete_motion (ha : ContDiff ℝ 1 A) (hb : ∀ x, ‖A x‖ ≤ B) (x u : X) :
    ∃! f : ℝ → X × X, f 0 = (x,u) ∧ ∀ t, HasDerivAt f (field A (f t)) t := by
  have hs : ContDiff ℝ 1 (field A) := contDiff_snd.prodMk (ha.comp contDiff_fst)
  choose g ini dg using fun t : ℝ => span_solution ha hb x u
    (show 0 < |t| + 1 by positivity)
  let f := fun t => g t t
  have df (t : ℝ) : HasDerivAt f (field A (f t)) t := by
    have hnear : f =ᶠ[𝓝 t] g t := by
      filter_upwards [continuous_abs.continuousAt.eventually
        (gt_mem_nhds (lt_add_one |t|))] with r hr
      apply agree_at hs _ _ ((ini r).trans (ini t).symm)
      · intro s h
        exact dg r s ⟨by linarith only [h.1], by linarith only [h.2]⟩
      · intro s h
        exact dg t s ⟨by linarith only [h.1,hr],by linarith only [h.2,hr]⟩
    exact (dg t t ⟨by linarith only [neg_abs_le t],by linarith only [le_abs_self t]⟩
      ).congr_of_eventuallyEq hnear
  refine ⟨f,⟨ini 0,df⟩,?_⟩
  rintro h ⟨hi,dh⟩
  funext t
  exact agree_at hs (fun s _ => dh s) (fun s _ => df s) (hi.trans (ini 0).symm)

/-- The global trajectory gives genuine Newton segments of every duration. -/
theorem complete_newton (ha : ContDiff ℝ 1 A) (hb : ∀ x, ‖A x‖ ≤ B) (x u : X) :
    ∃ q v : ℝ → X, q 0 = x ∧ v 0 = u ∧ ∀ T, Newton A q v T := by
  obtain ⟨f,⟨hi,hd⟩,_⟩ := complete_motion ha hb x u
  exact ⟨fun t => (f t).1,fun t => (f t).2,congrArg Prod.fst hi,congrArg Prod.snd hi,
    fun _ => ⟨fun t _ => (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (hd t),
      fun t _ => (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (hd t)⟩⟩

omit [FiniteDimensional ℝ X] in
/-- A segment agrees throughout its own time interval with any other
solution from the same launch. The acceleration need only be C¹. -/
theorem Newton.agree {q v r w : ℝ → X} {T : ℝ} (a : Newton A q v T) (b : Newton A r w T)
    (ha : ContDiff ℝ 1 A) (hq : q 0 = r 0) (hv : v 0 = w 0) :
    EqOn q r (Icc 0 T) ∧ EqOn v w (Icc 0 T) := by
  let f := fun t => (q t,v t)
  let g := fun t => (r t,w t)
  have hf (t : ℝ) (h : t ∈ Icc 0 T) : HasDerivAt f (field A (f t)) t :=
    (a.position t h).prodMk (a.speed t h)
  have hg (t : ℝ) (h : t ∈ Icc 0 T) : HasDerivAt g (field A (g t)) t :=
    (b.position t h).prodMk (b.speed t h)
  have hs : ContDiff ℝ 1 (field A) := contDiff_snd.prodMk (ha.comp contDiff_fst)
  have cf := HasDerivAt.continuousOn hf
  have cg := HasDerivAt.continuousOn hg
  obtain ⟨K,hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg))
    hs.locallyLipschitz.locallyLipschitzOn
  have eq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => field A)
    (s := fun _ => f '' Icc 0 T ∪ g '' Icc 0 T) (fun _ _ => hl)
    cf (fun s h => (hf s (Ico_subset_Icc_self h)).hasDerivWithinAt)
    (fun s h => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self h)))
    cg (fun s h => (hg s (Ico_subset_Icc_self h)).hasDerivWithinAt)
    (fun s h => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self h)))
    (Prod.ext hq hv)
  exact ⟨fun _ h => congrArg Prod.fst (eq h),fun _ h => congrArg Prod.snd (eq h)⟩

assert_kernel_only complete_motion
assert_kernel_only complete_newton
assert_kernel_only Newton.agree

end TetraStereo.Engine.RingSaddle.Flight
end
