import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransferMinimum
import TetraStereo.Engine.RingRotorRefOrderAxis

/-!
# Resting trials with the invisible coordinates removed

A rival need not have a complete flow. A zero-cost report at each
position supplies a sequence of global trajectories with convergent
initial position and vanishing speed. Resampling those same trajectories
at a prescribed lag recovers its projected resting launch.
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

def ticket (J : X →L[ℝ] X) (p : Ticket X) : Ticket X := (J p.1,J p.2.1,p.2.2)

def projected (J : X →L[ℝ] X) (F : X → X) (L : Set ℝ) :=
  closure (ticket J '' possible (travel F L))

theorem projected_eq (he : observation F L = observation G M) (J : X →L[ℝ] X) :
    projected J F L = projected J G M := by
  have hc : Continuous (ticket J) := by unfold ticket; fun_prop
  have eq (F : X → X) (L : Set ℝ) :
      projected J F L = closure (ticket J '' observation F L) := by
    refine Set.Subset.antisymm (closure_mono (image_mono subset_closure)) ?_
    exact closure_minimal (image_closure_subset_closure_image hc) isClosed_closure
  rw [eq,eq,he]

omit [InnerProductSpace ℝ X] in
theorem speed_limit {a : ℕ → ℝ} {p : ℕ → X}
    (ht : Tendsto a atTop (𝓝 0)) (hk : ∀ n, kinetic (p n) < a n) :
    Tendsto p atTop (𝓝 0) := by
  have b (n : ℕ) : ‖p n‖ ≤ Real.sqrt (2 * a n) := by
    apply Real.le_sqrt_of_sq_le
    have h := hk n
    unfold kinetic at h
    linarith
  apply squeeze_zero_norm b
  simpa only [mul_zero,Real.sqrt_zero] using (ht.const_mul 2).sqrt

theorem rest_report (hc : Complete F) (ht : t ∈ L) (x : X) :
    (x,(hc.atTime t (x,0)).1,0) ∈ observation F L := by
  let f := fun C : ℝ => (x,(hc.atTime t (x,0)).1,C)
  have hs : closure (Ioi (0:ℝ)) ⊆ f ⁻¹' observation F L := by
    refine closure_minimal ?_ (isClosed_closure.preimage (by unfold f; fun_prop))
    intro c hc'
    exact cloud.contains hc (subset_closure ht) (by simpa [kinetic] using hc')
  rw [closure_Ioi] at hs
  exact hs self_mem_Ici

variable [FiniteDimensional ℝ X]

theorem recorded (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hm : ∀ q v, Motion G q v → Motion F (J ∘ q) (J ∘ v))
    (hr : (x,y,0) ∈ observation G M) (ht : t ∈ M) :
    (J x,(hc.atTime t (J x,0)).1,0) ∈ projected J G M := by
  obtain ⟨a,ha,ta⟩ := mem_closure_iff_seq_limit.mp hr
  have ex (n : ℕ) : ∃ p : X, kinetic p < (a n).2.2 ∧
      (J (a n).1,(hc.atTime t (J (a n).1,J p)).1,(a n).2.2) ∈
        ticket J '' possible (travel G M) := by
    obtain ⟨b,⟨q,v,u,m,_,hx,_,hb⟩,hk⟩ := ha n
    rw [← hb] at hk
    refine ⟨v 0,hk,⟨q 0,q t,(a n).2.2⟩,⟨_,⟨_,_,t,m,ht,rfl,rfl,rfl⟩,hk⟩,?_⟩
    have p := hc.actual hf (hm q v m) t
    simp only [Function.comp_apply] at p
    rw [← hx,Complete.atTime,p]
    rfl
  choose p hp he using ex
  have tp := speed_limit ta.snd_nhds.snd_nhds hp
  have tx := J.continuous.continuousAt.tendsto.comp ta.fst_nhds
  have tv : Tendsto (fun n => J (p n)) atTop (𝓝 0) := by
    simpa only [map_zero,Function.comp_def] using J.continuous.continuousAt.tendsto.comp tp
  have ty := ((hc.at_continuous hf t).continuousAt.tendsto.comp
    (tx.prodMk_nhds tv)).fst_nhds
  exact mem_closure_iff_seq_limit.mpr ⟨_,he,tx.prodMk_nhds
    (ty.prodMk_nhds ta.snd_nhds.snd_nhds)⟩

theorem extracted (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hm : ∀ q v, Motion G q v → Motion F (J ∘ q) (J ∘ v))
    (hk : IsCompact (closure M)) (hr : (x,y,0) ∈ projected J G M) :
    ∃ t ∈ closure M, (hc.atTime t (x,0)).1 = y := by
  obtain ⟨a,ha,ta⟩ := mem_closure_iff_seq_limit.mp hr
  have ex (n : ℕ) : ∃ (t : ℝ) (p : X), t ∈ closure M ∧ kinetic p < (a n).2.2 ∧
      (hc.atTime t ((a n).1,J p)).1 = (a n).2.1 := by
    obtain ⟨⟨x',y',b⟩,⟨w,⟨q,v,t,m,ht,hx,hy,hb⟩,hw⟩,eq⟩ := ha n
    rw [← eq]
    refine ⟨t,v 0,subset_closure ht,by simpa only [ticket,hb] using hw,?_⟩
    have e := hc.actual hf (hm q v m) t
    simp only [Function.comp_apply,hx,hy] at e
    exact congrArg Prod.fst e
  choose u p hu hp he using ex
  obtain ⟨t,ht,φ,mono,lim⟩ := hk.tendsto_subseq hu
  have tp := speed_limit ta.snd_nhds.snd_nhds hp
  have tv : Tendsto (fun n => J (p n)) atTop (𝓝 0) := by
    simpa only [map_zero,Function.comp_def] using J.continuous.continuousAt.tendsto.comp tp
  have tz := (ta.fst_nhds.prodMk_nhds tv).comp mono.tendsto_atTop
  have ty := ((hc.continuous hf).continuousAt.tendsto.comp (lim.prodMk_nhds tz)).fst_nhds
  exact ⟨t,ht,tendsto_nhds_unique ty ((ta.snd_nhds.fst_nhds.comp mono.tendsto_atTop).congr'
    (Eventually.of_forall fun n => (he (φ n)).symm))⟩

assert_kernel_only ticket
assert_kernel_only projected
assert_kernel_only projected_eq
assert_kernel_only speed_limit
assert_kernel_only rest_report
assert_kernel_only recorded
assert_kernel_only extracted

end Clock

end TetraStereo.Engine.RingSaddle.Passage
end
