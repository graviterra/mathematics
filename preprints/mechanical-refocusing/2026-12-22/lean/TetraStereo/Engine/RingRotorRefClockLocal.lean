import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockSelect

/-!
# From agreement at every launch to agreement at one fixed lag

At any resting launch where the target velocity is nonzero, conservation
of energy makes the velocity nonzero at every hit. If all the target
velocities vanish, the hits have zero velocity as well. The acceleration
then gives the same local uniqueness test away from equilibria.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology
open Endpoint Refocus

namespace Clock

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T P J : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {N : ℝ → X → X}
  {L M K : Set ℝ} {h t s k : ℝ} {x y z d : X}

def separates (hc : Complete F) (J : X →L[ℝ] X) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    (∀ x, (hc.atTime s (J x,0)).1 = (hc.atTime t (J x,0)).1) → s = t

theorem local_injective {q v : X → ℝ → X} (hc : Continuous (Function.uncurry v))
    (h : ∀ x t, HasDerivAt (q x) (v x t) t)
    (hz : v x t ≠ 0) :
    ∃ U ∈ 𝓝 x, ∃ a b : ℝ, a < t ∧ t < b ∧ ∀ y ∈ U, Set.InjOn (q y) (Ioo a b) := by
  let d := v x t
  have hp : 0 < ⟪d,v x t⟫_ℝ := by
    rw [show v x t = d from rfl,real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hz) _
  have ho : IsOpen {p : X × ℝ | 0 < ⟪d,v p.1 p.2⟫_ℝ} :=
    isOpen_lt continuous_const (continuous_const.inner hc)
  obtain ⟨U,hU,I,hI,sub⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds (x := (x,t)) hp)
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  refine ⟨U,hU,a,b,ha,hb,fun y hy => ?_⟩
  have der (u : ℝ) : HasDerivAt (fun w => ⟪d,q y w⟫_ℝ) ⟪d,v y u⟫_ℝ u :=
    (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt u (h y u)
  have mono : StrictMonoOn (fun w => ⟪d,q y w⟫_ℝ) (Ioo a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (continuous_iff_continuousAt.mpr (fun u => (der u).continuousAt)).continuousOn
    intro u hu
    rw [(der u).deriv]
    exact sub (show (y,u) ∈ U ×ˢ I from ⟨hy,hab (interior_subset hu)⟩)
  exact fun _ ha' _ hb' eq => mono.injOn ha' hb' (congrArg (innerSL ℝ d) eq)

theorem hit_velocity {q v : ℝ → X} (hf : Work F U) (m : Motion F q v)
    (eq : q t = q s) : v t = 0 ↔ v s = 0 := by
  have e := m.energy hf s t
  rw [eq,add_left_inj] at e
  have hz (w : X) : kinetic w = 0 ↔ w = 0 := by simp [kinetic]
  rw [← hz,← hz,e]

variable [FiniteDimensional ℝ X]

theorem select_rest (hc : Complete F) (hw : Work F U) (hf : AnalyticOnNhd ℝ F univ)
    (sep : separates hc J) (hs : 0 ≤ s) (hk : IsCompact K) (hg : interior K = ∅)
    (cover : ∀ x, ∃ t ∈ K, (hc.atTime t (J x,0)).1 = (hc.atTime s (J x,0)).1) :
    ∃ t ∈ K, ∀ x, (hc.atTime t (J x,0)).1 = (hc.atTime s (J x,0)).1 := by
  let q := fun x t => (hc.atTime t (J x,0)).1
  let v := fun x t => (hc.atTime t (J x,0)).2
  have m (x : X) : Motion F (q x) (v x) := hc.run (J x,0)
  have cs : Continuous (fun p : X × ℝ => hc.atTime p.2 (J p.1,0)) :=
    (hc.continuous hf.contDiff).comp
      (continuous_snd.prodMk ((J.continuous.comp continuous_fst).prodMk continuous_const))
  have cq : Continuous (Function.uncurry q) := cs.fst
  have cv : Continuous (Function.uncurry v) := cs.snd
  have closed : IsClosed {p : X × ℝ | q p.1 p.2 = q p.1 s} :=
    isClosed_eq cq (cq.comp (continuous_fst.prodMk continuous_const))
  have loc : ∃ t ∈ K, ∃ x, ∀ᶠ y in 𝓝 x, q y t = q y s := by
    by_cases nz : ∃ x, v x s ≠ 0
    · have ho : IsOpen {x | v x s ≠ 0} :=
        isOpen_ne.preimage (cv.comp (continuous_id'.prodMk continuous_const))
      refine select closed hk hg ho nz (fun y _ => cover y) ?_
      intro x hx t _ e
      have hv : v x t ≠ 0 := mt (hit_velocity hw (m x) e).mp hx
      obtain ⟨U,hU,a,b,ha,hb,inj⟩ := local_injective cv (fun y => (m y).position) hv
      exact ⟨U,hU,a,b,ha,hb,fun y hy _ hu _ hv h₁ h₂ => inj y hy hu hv (h₁.trans h₂.symm)⟩
    push Not at nz
    have some : ∃ x, F (q x s) ≠ 0 := by
      by_contra! h
      have e : s = s + 1 := by
        refine sep _ _ hs (by linarith) (fun y => ?_)
        have n : Motion F (fun _ => q y s) (fun _ => 0) :=
          ⟨fun u => hasDerivAt_const u _,fun u => by rw [h]; exact hasDerivAt_const u _⟩
        exact (n.unique hf.contDiff ((m y).shift s) (by simp) (by simp [nz]) 1).1
      linarith
    have ho : IsOpen {x | F (q x s) ≠ 0} :=
      isOpen_ne.preimage (hf.continuous.comp (cq.comp (continuous_id'.prodMk continuous_const)))
    refine select closed hk hg ho some (fun y _ => cover y) ?_
    intro x hx t _ e
    have acc : F (q x t) ≠ 0 := by rw [e]; exact hx
    obtain ⟨U,hU,a,b,ha,hb,inj⟩ := local_injective (v := fun y u => F (q y u))
      (hf.continuous.comp cq) (fun y => (m y).velocity) acc
    refine ⟨U,hU,a,b,ha,hb,fun y hy _ hu _ hv h₁ h₂ => inj y hy hu hv ?_⟩
    exact ((hit_velocity hw (m y) h₁).mpr (nz y)).trans
      ((hit_velocity hw (m y) h₂).mpr (nz y)).symm
  obtain ⟨t,ht,x,hx⟩ := loc
  have an (t : ℝ) : AnalyticOnNhd ℝ (fun y => q y t) univ := by
    intro y _
    exact analyticAt_fst.comp ((hc.analytic_atTime hf t _ (mem_univ _)).comp
      ((J.analyticAt y).prod analyticAt_const))
  exact ⟨t,ht,fun y => congrFun ((an t).eq_of_eventuallyEq (an s) hx) y⟩

assert_kernel_only separates
assert_kernel_only local_injective
assert_kernel_only hit_velocity
assert_kernel_only select_rest

end Clock

end TetraStereo.Engine.RingSaddle.Passage
end
