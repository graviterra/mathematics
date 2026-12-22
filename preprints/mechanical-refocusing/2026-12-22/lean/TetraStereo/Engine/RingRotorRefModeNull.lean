import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptoteNetwork

/-!
# The common refocusing subspace for a partially detected linear force

A kick belongs to this subspace when the linear response returns at every
observed duration and stays in the detector kernel between the endpoints.
Opposite large launches force every missed gradient to lie in this subspace.
Differentiating twice on each nondegenerate interval proves invariance
under the full linear operator. The detector need not commute with it.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set Filter
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h b σ K : ℝ} {q v : ℝ → X} {d : X}

/-- The absolute time convention permits either sign of observation time. -/
def quiet (A T : X →L[ℝ] X) (L : Set ℝ) : Submodule ℝ X where
  carrier := {d | ∃ q v : ℝ → X, q 0 = 0 ∧ v 0 = d ∧ Motion A q v ∧
    ∀ t ∈ L, q |t| = 0 ∧ ∀ s ∈ Icc 0 |t|, T (q s) = 0}
  zero_mem' := by
    refine ⟨fun _ => 0,fun _ => 0,rfl,rfl,⟨fun t => hasDerivAt_const t _,?_⟩,?_⟩
    · intro t
      rw [map_zero]
      exact hasDerivAt_const t _
    · simp
  add_mem' := by
    rintro _ _ ⟨q,v,hq,hv,m,h⟩ ⟨r,u,hr,hu,n,g⟩
    refine ⟨q+r,v+u,by simp [hq,hr],by simp [hv,hu],⟨?_,?_⟩,?_⟩
    · intro t
      exact (m.position t).add (n.position t)
    · intro t
      rw [Pi.add_apply,map_add]
      exact (m.velocity t).add (n.velocity t)
    · intro t ht
      refine ⟨by simp [(h t ht).1,(g t ht).1],fun s hs => ?_⟩
      simp [(h t ht).2 s hs,(g t ht).2 s hs]
  smul_mem' := by
    rintro a _ ⟨q,v,hq,hv,m,h⟩
    refine ⟨a • q,a • v,by simp [hq],by simp [hv],⟨?_,?_⟩,?_⟩
    · intro t
      exact (m.position t).const_smul a
    · intro t
      rw [Pi.smul_apply,map_smul]
      exact (m.velocity t).const_smul a
    · intro t ht
      refine ⟨by simp [(h t ht).1],fun s hs => ?_⟩
      simp [(h t ht).2 s hs]

theorem vanish_derivative (hh : 0 < h) (m : ∀ t, HasDerivAt q (v t) t)
    (hq : ∀ t ∈ Icc 0 h, T (q t) = 0) : ∀ t ∈ Icc 0 h, T (v t) = 0 := by
  intro t ht
  have p := uniqueDiffOn_Icc hh _ ht
  have dz : HasDerivWithinAt (T ∘ q) 0 (Icc 0 h) t :=
    (hasDerivWithinAt_const _ _ (0 : X)).congr_of_mem hq ht
  exact (((T.hasFDerivAt.comp_hasDerivAt t (m t)).hasDerivWithinAt.derivWithin p).symm.trans
    (dz.derivWithin p))

theorem quiet_invariant : ∀ d ∈ quiet A T L, A d ∈ quiet A T L := by
  rintro d ⟨q,v,hq,hv,m,h⟩
  refine ⟨A ∘ q,A ∘ v,by simp [hq],by simp [hv],⟨fun t =>
    A.hasFDerivAt.comp_hasDerivAt t (m.position t),fun t =>
    A.hasFDerivAt.comp_hasDerivAt t (m.velocity t)⟩,fun t ht => ?_⟩
  refine ⟨by simp [(h t ht).1],?_⟩
  rcases eq_or_ne t 0 with rfl|hn
  · simp [hq]
  · have hp := abs_pos.mpr hn
    exact vanish_derivative hp m.velocity (vanish_derivative hp m.position (h t ht).2)

theorem quiet_dark (hl : h ∈ L) (hn : h ≠ 0) (hd : d ∈ quiet A T L) : T d = 0 := by
  obtain ⟨q,v,hq,hv,m,g⟩ := hd
  rw [← hv]
  exact vanish_derivative (abs_pos.mpr hn) m.position (g h hl).2 0
    (left_mem_Icc.mpr (abs_nonneg _))

variable [FiniteDimensional ℝ X]

theorem absolute_carries (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hu : Work F U) (ha : Work G V) (hcarr : Carries (hc.atTime h) G) :
    Carries (hc.atTime |h|) G := by
  rcases le_total 0 h with hp|hn
  · rwa [abs_of_nonneg hp]
  rw [abs_of_nonpos hn,carries_iff (Census.symplectic hc hf hu _) (Census.reversible hc hf _) ha]
  intro z
  have e := hcarr.invariant (Census.symplectic hc hf hu _) (Census.reversible hc hf _) ha
    (hc.atTime (-h) z)
  rw [← hc.at_add hf,neg_add_cancel,hc.at_zero] at e
  exact e.symm

theorem carries_quiet (g : Detects F A T σ K) (o : Offset F A b)
    (hc : Complete F) (hf : ContDiff ℝ 1 F) (hu : Work F U) (ha : Work G V)
    (hcarr : ∀ t ∈ L, Carries (hc.atTime t) G) (x : X) : G x ∈ quiet A T L := by
  obtain ⟨w,u,hw,hu',mw⟩ := linear_response A (G x)
  refine ⟨w,u,hw,hu',mw,fun t ht => ?_⟩
  rcases eq_or_ne t 0 with rfl|hn
  · simp [hw]
  have c := absolute_carries hc hf hu ha (hcarr t ht)
  by_contra bad
  have test (e : w |t| = 0) : ∃ s ∈ Icc 0 |t|, T (w s) ≠ 0 := by
    by_contra! no
    exact bad ⟨e,no⟩
  obtain ⟨ε,hε,hg⟩ := g.gap o hc hf.continuous (abs_pos.mpr hn) mw hw test x 0
  obtain ⟨s,hs⟩ := hg.exists
  have eq (r : ℝ) : arrive hc |t| x 0 (u 0) r = (hc.atTime |t| (x,0)).1 := by
    rw [hu']
    have e := congrArg Prod.fst (c (x,0) r)
    exact e
  rw [eq,eq,sub_self,norm_zero] at hs
  exact hs.not_ge hε.le

theorem hidden_quiet (g : Detects F A T σ K) (o : Offset F A b)
    (hf : ContDiff ℝ 1 F) (hu : Work F U) (hv : Work G V)
    (he : observation F L = observation G M) (x : X) :
    (F-G) x ∈ quiet A T (closure L) :=
  carries_quiet g o (o.complete hf) hf hu (hu.minus hv)
    (fun _ ht => hidden_force _ hf hu hv ht he) x

assert_kernel_only vanish_derivative
assert_kernel_only quiet_invariant
assert_kernel_only quiet_dark
assert_kernel_only absolute_carries
assert_kernel_only carries_quiet
assert_kernel_only hidden_quiet

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
