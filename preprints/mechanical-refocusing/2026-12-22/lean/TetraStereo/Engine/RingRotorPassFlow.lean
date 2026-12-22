import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassDepend
import TetraStereo.Engine.RingRotorColorMapFlow

/-!
# The full phase map depends jointly on time and launch
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


theorem Motion.segment (h : Motion F q v) (t : ℝ) : Flight.Newton F q v t :=
  ⟨fun s _ => h.position s,fun s _ => h.velocity s⟩

theorem Motion.unique (hf : ContDiff ℝ 1 F) (h : Motion F q v)
    {r w : ℝ → X} (g : Motion F r w) (hx : q 0 = r 0) (hy : v 0 = w 0) (t : ℝ) :
    q t = r t ∧ v t = w t := by
  rcases le_total 0 t with ht | ht
  · obtain ⟨e,d⟩ := (h.segment t).agree (g.segment t) hf hx hy
    exact ⟨e (right_mem_Icc.mpr ht),d (right_mem_Icc.mpr ht)⟩
  · obtain ⟨e,d⟩ := ((h.reverse 0).segment (-t)).agree ((g.reverse 0).segment (-t)) hf
      (by simp [hx]) (by simp [hy])
    simpa using And.intro (e (right_mem_Icc.mpr (neg_nonneg.mpr ht)))
      (d (right_mem_Icc.mpr (neg_nonneg.mpr ht)))

namespace Complete
variable (hc : Complete F)

include hc in
theorem solution (x u : X) : ∃ z : ℝ → X × X, z 0 = (x,u) ∧
    ∀ t, HasDerivAt z (Flight.field F (z t)) t := by
  obtain ⟨q,v,hq,hv,h⟩ := hc x u
  exact ⟨fun t => (q t,v t),Prod.ext hq hv,fun t => (h.position t).prodMk (h.velocity t)⟩

def flow (z : X × X) : ℝ → X × X := (hc.solution z.1 z.2).choose

theorem start (z : X × X) : hc.flow z 0 = z := (hc.solution z.1 z.2).choose_spec.1

theorem solves (z : X × X) (t : ℝ) :
    HasDerivAt (hc.flow z) (Flight.field F (hc.flow z t)) t :=
  (hc.solution z.1 z.2).choose_spec.2 t

theorem run (z : X × X) :
    Motion F (fun t => (hc.flow z t).1) (fun t => (hc.flow z t).2) := by
  exact ⟨fun t => (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (hc.solves z t),
    fun t => (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (hc.solves z t)⟩

theorem actual (hf : ContDiff ℝ 1 F) (h : Motion F q v) (t : ℝ) :
    hc.flow (q 0,v 0) t = (q t,v t) :=
  Prod.ext ((hc.run _).unique hf h (by rw [hc.start]) (by rw [hc.start]) t).1
    ((hc.run _).unique hf h (by rw [hc.start]) (by rw [hc.start]) t).2


variable [FiniteDimensional ℝ X]

theorem continuous (hf : ContDiff ℝ 1 F) :
    Continuous (fun p : ℝ × X × X => hc.flow p.2 p.1) := by
  let H := fun z : ℝ × X × X => ((0 : ℝ),z.1 • Flight.field F z.2)
  have hh : ContDiff ℝ 1 H := by
    unfold H Flight.field
    fun_prop
  let w := fun (z : ℝ × X × X) (r : ℝ) => (z.1,hc.flow z.2 (z.1*r))
  have hw (z : ℝ × X × X) (t : ℝ) : HasDerivAt (w z) (H (w z t)) t := by
    have hd : HasDerivAt (fun r => z.1*r) z.1 t := by
      simpa using (hasDerivAt_id' t).const_mul z.1
    exact (hasDerivAt_const t z.1).prodMk ((hc.solves _ _).scomp t hd)
  have hi : Continuous (fun z => w z 0) := by
    simp only [w,mul_zero,start]
    exact continuous_id
  simpa only [w,mul_one] using (joint hh hw hi).snd

end Complete

theorem bounded_complete [FiniteDimensional ℝ X] (hf : ContDiff ℝ 1 F) {M : ℝ}
    (hb : ∀ q, ‖F q‖ ≤ M) : Complete F := by
  intro x u
  obtain ⟨f,⟨hi,hd⟩,_⟩ := Flight.complete_motion hf hb x u
  exact ⟨fun t => (f t).1,fun t => (f t).2,congrArg Prod.fst hi,congrArg Prod.snd hi,
    ⟨fun t => (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (hd t),
      fun t => (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt t (hd t)⟩⟩


assert_kernel_only Motion.segment
assert_kernel_only Motion.unique
assert_kernel_only Complete.solution
assert_kernel_only Complete.start
assert_kernel_only Complete.solves
assert_kernel_only Complete.run
assert_kernel_only Complete.actual
assert_kernel_only Complete.continuous
assert_kernel_only bounded_complete

end TetraStereo.Engine.RingSaddle.Passage
end
