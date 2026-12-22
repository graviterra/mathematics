import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGermPhase
import TetraStereo.Engine.RingRotorRefCloud

/-!
# A single unpooled lag reveals the entire zero-velocity launch map
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

variable {a j t : ℝ}


theorem at_rest_iff (hc : Complete F) (hd : ContDiff ℝ 1 F) :
    (x,y,0) ∈ observation F {h} ↔ (hc.atTime h (x,0)).1 = y := by
  constructor
  · intro hz
    obtain ⟨a,ha,ta⟩ := mem_closure_iff_seq_limit.mp hz
    have ex (n : ℕ) : ∃ p : X, (hc.atTime h ((a n).1,p)).1 = (a n).2.1 ∧
        ‖p‖ ≤ Real.sqrt (2 * (a n).2.2) := by
      obtain ⟨r,⟨q,v,t,m,ht,hx,hy,ek⟩,hk⟩ := ha n
      have ht' : t = h := mem_singleton_iff.mp ht
      subst t
      rw [← ek] at hk
      refine ⟨v 0,?_,?_⟩
      · rw [← hx,Complete.atTime,hc.actual hd m]
        exact hy
      · apply Real.le_sqrt_of_sq_le
        unfold kinetic at hk
        linarith
    choose p he hp using ex
    have tp : Tendsto p atTop (𝓝 0) := by
      apply squeeze_zero_norm hp
      simpa only [mul_zero,Real.sqrt_zero] using ((ta.snd_nhds.snd_nhds.const_mul 2).sqrt)
    have tg := ((hc.at_continuous hd h).continuousAt.tendsto.comp
      (ta.fst_nhds.prodMk_nhds tp)).fst_nhds
    exact tendsto_nhds_unique tg (ta.snd_nhds.fst_nhds.congr' (Eventually.of_forall fun n => (he n).symm))
  · rintro rfl
    let f := fun C : ℝ => (x,(hc.atTime h (x,0)).1,C)
    have hs : closure (Ioi (0:ℝ)) ⊆ f ⁻¹' observation F {h} := by
      refine closure_minimal ?_ (isClosed_closure.preimage (by unfold f; fun_prop))
      intro c hc'
      exact cloud.contains hc (subset_closure (mem_singleton _)) (by simpa [kinetic] using hc')
    rw [closure_Ioi] at hs
    exact hs (self_mem_Ici)

assert_kernel_only at_rest_iff

end TetraStereo.Engine.RingSaddle.Passage
end
