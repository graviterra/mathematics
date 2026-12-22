import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCentralReports

/-!
# Local symplectic models give a global obstruction along a velocity line

A separate smooth complete model may be used near every launch. Only its
germ in launch space matters. Agreement requires the actual collision-free
dynamics in both directions of time.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Punctured

open Set Filter Endpoint
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {W : X → ℝ} {Ω : Set X} {F H D : X → X} {h : ℝ} {z : X × X} {x p y : X}

def Matches (Ω : Set X) (F H : X → X) (z : X × X) :=
  ∀ q v, q 0 = z.1 → v 0 = z.2 → (Motion H q v ↔ Clear Ω F q v)

def Patch (Ω : Set X) (F : X → X) (z : X × X) :=
  ∃ (H : X → X) (Q : X → ℝ), Complete H ∧ ContDiff ℝ 1 H ∧ Work H Q ∧
    ∀ᶠ w in 𝓝 z, Matches Ω F H w

def Hits (Ω : Set X) (F : X → X) (z : X × X) (h : ℝ) (y : X) :=
  ∃ q v, Clear Ω F q v ∧ q 0 = z.1 ∧ v 0 = z.2 ∧ q h = y

theorem Matches.run (hm : Matches Ω F H z) (hc : Complete H) :
    Clear Ω F (fun t => (hc.flow z t).1) (fun t => (hc.flow z t).2) :=
  (hm _ _ (by rw [hc.start]) (by rw [hc.start])).mp (hc.run z)

theorem Patch.hit (hp : Patch Ω F z) (h : ℝ) : ∃ y, Hits Ω F z h y := by
  obtain ⟨H,Q,hc,_,_,hm⟩ := hp
  exact ⟨_,_,_,hm.self_of_nhds.run hc,by rw [hc.start],by rw [hc.start],rfl⟩

theorem Patch.launch (hn : Patch Ω F (x,p)) :
    ∃ q v, q 0 = x ∧ v 0 = p ∧ Clear Ω F q v ∧
      ∀ r w, r 0 = x → w 0 = p → Clear Ω F r w → ∀ t, q t = r t ∧ v t = w t := by
  obtain ⟨H,Q,hc,hd,_,hm⟩ := hn
  obtain ⟨q,v,hq,hv,m⟩ := hc x p
  have he := hm.self_of_nhds
  exact ⟨q,v,hq,hv,(he q v hq hv).mp m,fun r w hr hw n =>
    m.unique hd ((he r w hr hw).mpr n) (hq.trans hr.symm) (hv.trans hw.symm)⟩

theorem Hits.eq (hy : Hits Ω F z h y) (hm : Matches Ω F H z)
    (hc : Complete H) (hd : ContDiff ℝ 1 H) : y = (hc.atTime h z).1 := by
  obtain ⟨q,v,m,hq,hv,rfl⟩ := hy
  have a := hc.actual hd ((hm q v hq hv).mpr m) h
  rw [hq,hv,Prod.mk.eta] at a
  exact (congrArg Prod.fst a).symm

/-- Local version of the position component of the vertical shear law.
Surjectivity of the derivative follows here from time reversal. -/
theorem vertical_at {P : X × X → X × X} (hp : Symplectic P) (hr : Endpoint.Reversible P)
    (hw : WorkOn Ω D W) (hx : z.1 ∈ Ω) (hy : (P z).1 ∈ Ω)
    (he : ∀ᶠ w in 𝓝 z, W (P w).1 = W w.1) :
    (fderiv ℝ P z (0,D z.1)).1 = 0 := by
  have a := (hw (P z).1 hy).comp z (hp.diff z).hasFDerivAt.fst
  have b := (hw z.1 hx).comp z hasFDerivAt_fst
  have e : (W ∘ fun w => (P w).1) =ᶠ[𝓝 z] W ∘ Prod.fst := he
  have k (w : X × X) : ⟪-D (P z).1,(fderiv ℝ P z w).1⟫_ℝ = ⟪-D z.1,w.1⟫_ℝ :=
    DFunLike.congr_fun ((a.congr_of_eventuallyEq e.symm).unique b) w
  let Q := rev ∘ P ∘ rev
  have inv : P ∘ Q = id := funext fun u => (hr _).trans (rev_rev u)
  have iq : Q (P z) = z := (congrArg rev (hr z)).trans (rev_rev z)
  have j := fderiv_comp (P z) (hp.diff _) ((hp.inverse hr).diff (P z))
  change fderiv ℝ (P ∘ Q) (P z) = (fderiv ℝ P (Q (P z))).comp (fderiv ℝ Q (P z)) at j
  rw [inv,fderiv_id,iq] at j
  apply ext_inner_right ℝ
  intro u
  let w := fderiv ℝ Q (P z) (0,u)
  have rw' : fderiv ℝ P z w = (0,u) := (DFunLike.congr_fun j (0,u)).symm
  have f := hp.form z (0,D z.1) w
  have g := k w
  rw [rw'] at f g
  have g' : ⟪D z.1,w.1⟫_ℝ = 0 := by simpa using g.symm
  simpa [omega,real_inner_comm (D z.1),g'] using f

variable [FiniteDimensional ℝ X]

/-- A missed gradient would give a whole velocity line with the same arrival.
The models need only cover the launches on this one line. -/
theorem fixed.collapse (hi : fixed Ω F W h) (hw : WorkOn Ω D W)
    (hn : ∀ s : ℝ, Patch Ω F (x,p+s • D x)) :
    ∃ y, ∀ s : ℝ, Hits Ω F (x,p+s • D x) h y := by
  let u := fun s : ℝ => (x,p+s • D x)
  have du (s : ℝ) : HasDerivAt u (0,D x) s := by
    simpa [u] using (hasDerivAt_const s x).prodMk
      (((hasDerivAt_id' s).smul_const (D x)).const_add p)
  choose y hy using fun s => (hn s).hit h
  have dy (s : ℝ) : HasDerivAt y 0 s := by
    obtain ⟨H,Q,hc,hd,hq,hm⟩ := hn s
    have hp := Census.symplectic hc hd hq h
    have a := hm.self_of_nhds.run hc
    have hx : (u s).1 ∈ Ω := by simpa only [hc.start] using a.2 0
    have he : ∀ᶠ w in 𝓝 (u s), W (hc.atTime h w).1 = W w.1 := by
      filter_upwards [hm] with w hmw
      simpa only [hc.start] using hi _ _ (hmw.run hc)
    have g := vertical_at hp (Census.reversible hc hd h) hw hx (a.2 h) he
    have d := (hp.diff (u s)).hasFDerivAt.fst.comp_hasDerivAt s (du s)
    change HasDerivAt ((fun z => (hc.atTime h z).1) ∘ u)
      (fderiv ℝ (hc.atTime h) (u s) (0,D (u s).1)).1 s at d
    rw [g] at d
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [(du s).continuousAt.eventually hm] with r hr
    exact (hy r).eq hr hc hd
  refine ⟨y 0,fun s => ?_⟩
  have eq := is_const_of_deriv_eq_zero (fun r => (dy r).differentiableAt)
    (fun r => (dy r).deriv) s 0
  exact eq ▸ hy s

assert_kernel_only Matches.run
assert_kernel_only Patch.hit
assert_kernel_only Patch.launch
assert_kernel_only Hits.eq
assert_kernel_only vertical_at
assert_kernel_only fixed.collapse

end TetraStereo.Engine.RingSaddle.Passage.Punctured
end
