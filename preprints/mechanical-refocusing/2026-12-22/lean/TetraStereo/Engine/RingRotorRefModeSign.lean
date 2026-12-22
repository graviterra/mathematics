import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModeProjection

/-!
# Recovering a common sign from unsigned mode readings

An unlabelled observation at several times can pool the two possible
signs of a resonant coordinate. At each individual competitor lag, a
continuous reversible phase map has to choose one sign for every launch.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set Filter
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h b σ K : ℝ} {q v : ℝ → X} {d : X}

variable {k a : ℝ}

theorem sign_rigidity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E →L[ℝ] ℝ) (f : E → ℝ) (hf : Continuous f)
    (hr : ∀ z, ∃ w, g w = f z ∧ f w = g z)
    (ha : ∀ z, f z = g z ∨ f z = -g z) :
    (∀ z, f z = g z) ∨ (∀ z, f z = -g z) := by
  by_contra! no
  obtain ⟨⟨x,hx⟩,y,hy⟩ := no
  have hn := (ha x).resolve_left hx
  have hp := (ha y).resolve_right hy
  have both : ∃ p, 0 < g p ∧ f p < 0 := by
    obtain ⟨w,hw,hw'⟩ := hr x
    have nx : 0 ≠ g x := fun e => hx (by linarith)
    rcases lt_or_gt_of_ne nx with h|h
    · exact ⟨x,by linarith,by linarith⟩
    · exact ⟨w,by linarith,by linarith⟩
  obtain ⟨p,gp,fp⟩ := both
  have lin : IsLinearMap ℝ g := ⟨map_add g,map_smul g⟩
  have same (w : E) (hw : f w = 0) : g w = 0 := by
    rcases ha w with h|h <;> linarith
  have ny : 0 ≠ g y := fun e => hy (by linarith)
  rcases lt_or_gt_of_ne ny with h|h
  · have hY : 0 < g y := by linarith
    obtain ⟨z,hz,ez⟩ := (convex_halfSpace_gt lin 0).isPreconnected.intermediate_value
      (a := p) (b := y) gp hY hf.continuousOn (show (0:ℝ) ∈ Icc (f p) (f y) from
        ⟨fp.le,by linarith⟩)
    exact (show 0 < g z from hz).ne (same z ez).symm
  · obtain ⟨w,hw,hw'⟩ := hr p
    have hY : g y < 0 := by linarith
    have hw₁ : g w < 0 := hw.trans_lt fp
    obtain ⟨z,hz,ez⟩ := (convex_halfSpace_lt lin 0).isPreconnected.intermediate_value
      (a := y) (b := w) hY hw₁ hf.continuousOn (show (0:ℝ) ∈ Icc (f y) (f w) from
        ⟨by linarith,by linarith⟩)
    exact (show g z < 0 from hz).ne (same z ez)

/-- A linear observation of the endpoint equals a fixed multiple of
the same observation of the starting point for every launch. -/
def Reads (F : X → X) (d : X) (h a : ℝ) :=
  ∀ q v, Motion F q v → ⟪d,q h⟫_ℝ = a*⟪d,q 0⟫_ℝ

theorem Reads.velocity (r : Reads F d h a) (m : Motion F q v) :
    ⟪d,v h⟫_ℝ = a*⟪d,v 0⟫_ℝ := by
  have eq : (fun s => ⟪d,q (s+h)⟫_ℝ) = (fun s => a*⟪d,q s⟫_ℝ) :=
    funext fun s => by simpa only [add_zero] using r _ _ (m.shift s)
  have dx : HasDerivAt (fun s => ⟪d,q (s+h)⟫_ℝ) ⟪d,v h⟫_ℝ 0 := by
    have dh : HasDerivAt (fun s => q (s+h)) (v h) 0 := by
      simpa only [add_comm h,zero_add] using (m.shift h).position 0
    exact (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt _ dh
  rw [eq] at dx
  exact dx.unique (((innerSL ℝ d).hasFDerivAt.comp_hasDerivAt 0 (m.position 0)).const_mul a)

theorem Axis.reads (r : Axis F d k) (hs : Real.sin (k*h) = 0) :
    Reads F d h (Real.cos (k*h)) := by
  intro q v m
  have mm : Motion (Census.Spring.force k) (fun t => ⟪d,q t⟫_ℝ) (fun t => ⟪d,v t⟫_ℝ) :=
    project_motion m r.project
  have eq := (mm.unique (Census.Spring.smooth k)
    (Census.Spring.motion r.positive.ne' ⟪d,q 0⟫_ℝ ⟪d,v 0⟫_ℝ)
    (by simp [Census.Spring.position]) (by simp [Census.Spring.velocity]) h).1
  rw [mul_comm (Real.cos _)]
  simpa only [Census.Spring.position,hs,mul_zero,add_zero] using eq

theorem transfer_endpoints (he : observation F L = observation G M) (P : X → X → Prop)
    (hc : IsClosed {z : Ticket X | P z.1 z.2.1})
    (hp : ∀ t ∈ L, ∀ q v, Motion F q v → P (q 0) (q t))
    (ht : h ∈ M) (m : Motion G q v) : P (q 0) (q h) := by
  have hs : observation F L ⊆ {z : Ticket X | P z.1 z.2.1} := by
    refine closure_minimal ?_ hc
    rintro ⟨x,y,r⟩ ⟨_,⟨p,u,t,n,hl,rfl,rfl,rfl⟩,_⟩
    exact hp t hl p u n
  rw [he] at hs
  exact @hs (q 0,q h,kinetic (v 0)+1) (subset_closure
    (show (q 0,q h,kinetic (v 0)+1) ∈ possible (travel G M) from
      ⟨_,⟨q,v,h,m,ht,rfl,rfl,rfl⟩,lt_add_one _⟩))

theorem Reads.transfer (he : observation F L = observation G M)
    (hp : ∀ t ∈ L, Reads F d t a) (ht : h ∈ M) : Reads G d h a := by
  intro q v m
  exact transfer_endpoints he (fun x y => ⟪d,y⟫_ℝ = a*⟪d,x⟫_ℝ)
    (isClosed_eq (by fun_prop) (by fun_prop)) hp ht m

variable [FiniteDimensional ℝ X]

theorem signed (he : observation F L = observation G M)
    (hp : ∀ t ∈ L, Reads F d t 1 ∨ Reads F d t (-1))
    (hg : Complete G) (hd : ContDiff ℝ 1 G) (ht : h ∈ M) :
    Reads G d h 1 ∨ Reads G d h (-1) := by
  let g := (innerSL ℝ d).comp (ContinuousLinearMap.fst ℝ X X)
  let f := g ∘ hg.atTime h
  have hf : Continuous f := g.continuous.comp (hg.at_continuous hd h)
  have hr (z : X × X) : ∃ w, g w = f z ∧ f w = g z := by
    refine ⟨Endpoint.rev (hg.atTime h z),rfl,?_⟩
    rw [show f = g ∘ hg.atTime h from rfl,Function.comp_apply,Census.reversible hg hd h]
    rfl
  let P := fun x y : X => ⟪d,y⟫_ℝ = ⟪d,x⟫_ℝ ∨ ⟪d,y⟫_ℝ = -⟪d,x⟫_ℝ
  have hc : IsClosed {z : Ticket X | P z.1 z.2.1} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))
  have ok (t : ℝ) (hl : t ∈ L) (p u : ℝ → X) (n : Motion F p u) : P (p 0) (p t) := by
    rcases hp t hl with plus|minus
    · exact Or.inl (by simpa using plus p u n)
    · exact Or.inr (by simpa using minus p u n)
  have ha (z : X × X) : f z = g z ∨ f z = -g z := by
    have e := transfer_endpoints he P hc ok ht (hg.run z)
    rw [hg.start] at e
    exact e
  have run (q v : ℝ → X) (m : Motion G q v) :
      f (q 0,v 0) = ⟪d,q h⟫_ℝ := by
    unfold f
    rw [Function.comp_apply,Complete.atTime,hg.actual hd m]
    rfl
  rcases sign_rigidity g f hf hr ha with plus|minus
  · exact Or.inl fun q v m => by rw [one_mul,← run q v m,plus]; rfl
  · exact Or.inr fun q v m => by rw [neg_one_mul,← run q v m,minus]; rfl

assert_kernel_only sign_rigidity
assert_kernel_only Reads.velocity
assert_kernel_only Axis.reads
assert_kernel_only transfer_endpoints
assert_kernel_only Reads.transfer
assert_kernel_only signed

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
