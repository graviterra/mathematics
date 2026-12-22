import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPatchLaw
import TetraStereo.Engine.RingRotorRefModePhase

/-!
# Local reports transfer every analytic endpoint identity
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


/-- An analytic identity of all departing and arriving positions can be
transferred through an arbitrarily small zero-budget report germ. Only
the receiving system must have a complete analytic flow returning the resting launch at each surveyed time. -/
theorem SameGerm.transfer (he : SameGerm F G L M x) (hc : Complete G)
    (hg : AnalyticOnNhd ℝ G univ) (hx : ∀ t ∈ M, (hc.atTime t (x,0)).1 = x)
    (f : X × X → ℝ) (ha : AnalyticOnNhd ℝ f univ)
    (hp : ∀ t ∈ L, ∀ q v, Motion F q v → f (q 0,q t) = 0)
    (ht : h ∈ M) (m : Motion G q v) : f (q 0,q h) = 0 := by
  have hs : observation F L ⊆ {z : Ticket X | f (z.1,z.2.1) = 0} := by
    have hf := ha.continuous
    refine closure_minimal ?_ (isClosed_eq (hf.comp (by fun_prop : Continuous
      (fun z : Ticket X => (z.1,z.2.1)))) continuous_const)
    rintro ⟨u,w,b⟩ ⟨_,⟨p,y,t,n,hl,rfl,rfl,rfl⟩,_⟩
    exact hp t hl p y n
  let g (z : X × X) := (z.1,(hc.atTime h z).1)
  have ga : AnalyticOnNhd ℝ g univ := fun z hz =>
    analyticAt_fst.prod (analyticAt_fst.comp (hc.analytic_atTime hg h z hz))
  let ticket (z : X × X) : Ticket X := (z.1,(hc.atTime h z).1,kinetic z.2)
  have ct : Continuous ticket := by
    have hc' := hc.at_continuous hg.contDiff h
    unfold ticket kinetic
    fun_prop
  have hit : ticket (x,0) = (x,x,0) := by simp [ticket,hx h ht,kinetic]
  have tt : Tendsto ticket (𝓝 (x,0)) (𝓝 (x,x,0)) := hit ▸ ct.continuousAt
  have loc : (f ∘ g) =ᶠ[𝓝 (x,0)] (fun _ => 0) := by
    filter_upwards [tt.eventually he] with z hz
    have rep : ticket z ∈ observation G M := by
      apply mem_closure_iff_seq_limit.mpr
      refine ⟨fun n => (z.1,(hc.atTime h z).1,kinetic z.2 + (1:ℝ)/(n+1)),?_,?_⟩
      · exact fun n => ⟨_,⟨_,_,h,hc.run z,ht,by rw [hc.start],rfl,by rw [hc.start]⟩,
          lt_add_of_pos_right _ (by positivity)⟩
      · have hp : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hr : Tendsto (fun n : ℕ => kinetic z.2 + (1:ℝ)/(n+1)) atTop (𝓝 (kinetic z.2)) :=
          by simpa only [add_zero] using hp.const_add (kinetic z.2)
        exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hr)
    exact hs (hz.mpr rep)
  have eq := (ha.comp ga (mapsTo_univ _ _)).eq_of_eventuallyEq
    (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : X × X => (0:ℝ)) univ) loc
  simpa only [Function.comp_apply,g,Complete.atTime,hc.actual hg.contDiff m] using congrFun eq (q 0,v 0)

assert_kernel_only SameGerm.transfer

end TetraStereo.Engine.RingSaddle.Passage
end
