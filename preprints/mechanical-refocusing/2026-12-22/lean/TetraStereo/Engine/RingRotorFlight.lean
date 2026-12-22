import TetraStereo.KernelOnly
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform control of Newton trajectories from one configuration

The estimates hold for every solution on the test interval, including
ones whose launch velocity depends on the interval. Picard supplies the
individual witness solutions.
-/
set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Flight

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X → X} {q v : ℝ → X} {T t R B V : ℝ} {x : X}

structure Newton (A : X → X) (q v : ℝ → X) (T : ℝ) : Prop where
  position : ∀ t ∈ Icc 0 T, HasDerivAt q (v t) t
  speed : ∀ t ∈ Icc 0 T, HasDerivAt v (A (q t)) t

theorem start [CompleteSpace X] (h : ContDiffAt ℝ 1 A x) (u : X) :
    ∃ q v : ℝ → X, q 0 = x ∧ v 0 = u ∧
      ∀ᶠ T in 𝓝[>] (0:ℝ), Newton A q v T := by
  let G : X × X → X × X := fun y => (y.2,A y.1)
  have hg : ContDiffAt ℝ 1 G (x,u) :=
    contDiffAt_snd.prodMk (h.comp (x,u) contDiffAt_fst)
  obtain ⟨γ,ini,ε,pe,der⟩ :=
    hg.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨fun t => (γ t).1,fun t => (γ t).2,congrArg Prod.fst ini,congrArg Prod.snd ini,?_⟩
  filter_upwards [Ioo_mem_nhdsGT pe] with T hT
  have d (t : ℝ) (ht : t ∈ Icc 0 T) := der t (by constructor <;> linarith only [ht.1,ht.2,hT.2,pe])
  exact ⟨fun t ht => (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (d t ht),
    fun t ht => (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (d t ht)⟩

theorem travel (der : ∀ t ∈ Icc 0 T, HasDerivAt q (v t) t)
    (ht : t ∈ Icc 0 T) (cap : ∀ s ∈ Ico 0 t, ‖v s‖ ≤ B) :
    ‖q t - q 0‖ ≤ B * t := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
    (f := q) (f' := v) (fun s hs => (der s (sub hs)).hasDerivWithinAt)
    cap t (right_mem_Icc.mpr ht.1)


theorem initial_tube (run : Newton A q v T)
    (pv : ‖v 0‖ ≤ V) (pb : 0 ≤ B)
    (localBound : ∀ z, ‖z - q 0‖ < R → ‖A z‖ ≤ B)
    (small : (V + B * T) * T < R) :
    ∀ t ∈ Icc 0 T, ‖q t - q 0‖ < R := by
  let d := fun t => ‖q t - q 0‖
  let hit : Set ℝ := Icc 0 T ∩ d ⁻¹' Ici R
  have cont : ContinuousOn d (Icc 0 T) :=
    ((show ContinuousOn q (Icc 0 T) from
      fun s hs => (run.position s hs).continuousAt.continuousWithinAt).sub continuousOn_const).norm
  have compact : IsCompact hit := isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  intro s hs
  by_contra! bad
  obtain ⟨r,hr,hfirst⟩ := compact.exists_isLeast ⟨s,hs,bad⟩
  have inside (u : ℝ) (hu : u ∈ Ico 0 r) : d u < R := by
    by_contra! outside
    exact hu.2.not_ge (hfirst (show u ∈ hit from
      ⟨⟨hu.1,hu.2.le.trans hr.1.2⟩,outside⟩))
  have speed (u : ℝ) (hu : u ∈ Ico 0 r) : ‖v u‖ ≤ V+B*T := by
    have ut := hu.2.le.trans hr.1.2
    have acc (w : ℝ) (hw : w ∈ Ico 0 u) : ‖A (q w)‖ ≤ B :=
      localBound _ (inside w ⟨hw.1,hw.2.trans hu.2⟩)
    have e := travel run.speed ⟨hu.1,ut⟩ acc
    exact (norm_le_norm_sub_add (v u) (v 0)).trans
      (by linarith only [e,pv,mul_le_mul_of_nonneg_left ut pb])
  have vpos := (norm_nonneg _).trans pv
  have tr := travel run.position hr.1 speed
  have wt := mul_le_mul_of_nonneg_left hr.1.2 (add_nonneg vpos (mul_nonneg pb (hs.1.trans hs.2)))
  exact (show R ≤ d r from hr.2).not_gt (tr.trans_lt (wt.trans_lt small))


theorem ballistic (run : Newton A q v T) (pb : 0 ≤ B)
    (cap : ∀ s ∈ Icc 0 T, ‖A (q s)‖ ≤ B) (ht : t ∈ Icc 0 T) :
    ‖q t - (q 0 + t • v 0)‖ ≤ (B * T) * t := by
  let r := fun u : ℝ => q u - u • v 0
  have dr (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt r (v s - v 0) s := by
    simpa [r] using (run.position s hs).sub ((hasDerivAt_id' s).smul_const (v 0))
  have bound (s : ℝ) (hs : s ∈ Ico 0 t) : ‖v s - v 0‖ ≤ B*T := by
    have st := hs.2.le.trans ht.2
    exact (travel run.speed ⟨hs.1,st⟩
      (fun u hu => cap u ⟨hu.1,hu.2.le.trans st⟩)).trans (mul_le_mul_of_nonneg_left st pb)
  have e := travel (v := fun s => v s - v 0) dr ht bound
  simpa only [r,zero_smul,sub_zero,sub_sub,add_comm] using e

/-- Uniform over all trajectories in a bounded launch family,
even if a different velocity is chosen for each deadline. -/
theorem uniform (h : ContinuousAt A x) (V : ℝ) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ q v : ℝ → X, Newton A q v T → q 0 = x → ‖v 0‖ ≤ V →
      ∀ t ∈ Icc 0 T, ‖q t - (x + t • v 0)‖ ≤ ε * t := by
  obtain ⟨R,pr,low⟩ := Metric.continuousAt_iff.mp h 1 one_pos
  let B := ‖A x‖ + 1
  have pb : 0 < B := by unfold B; positivity
  have rad : ∀ᶠ T in 𝓝 (0:ℝ), (V+B*T)*T < R :=
    (show Continuous (fun T : ℝ => (V+B*T)*T) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp [pr]))
  filter_upwards [rad.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT (div_pos pe pb)]
    with T small ht
  intro q v run ini budget t u
  have bound (z : X) (hz : ‖z - q 0‖ < R) : ‖A z‖ ≤ B := by
    rw [ini,← dist_eq_norm] at hz
    have c := low hz
    rw [dist_eq_norm] at c
    exact (norm_le_norm_sub_add (A z) (A x)).trans
      (by unfold B; linarith only [c])
  have tube := initial_tube run budget pb.le bound small
  rw [← ini]
  refine (ballistic run pb.le (fun s hs => bound _ (tube s hs)) u).trans ?_
  exact mul_le_mul_of_nonneg_right (by
    rw [mul_comm]
    exact ((lt_div_iff₀ pb).mp ht.2).le) u.1

assert_kernel_only start
assert_kernel_only travel
assert_kernel_only initial_tube
assert_kernel_only ballistic
assert_kernel_only uniform

end TetraStereo.Engine.RingSaddle.Flight
end

