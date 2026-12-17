import TetraStereo.Combinatorics.UniversalMolJointSquareAvoid
import TetraStereo.Combinatorics.UniversalMolJointLoop

/-!
# No continuous planar map can separate the interior of a folded square

Mirrored boundary points agree. Thus the boundary image retraces
itself and the translated loop has a periodic square root. Shrinking
toward the centre preserves that parity under interior injectivity,
contradicting the half-turn test on an inner loop.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square
open Set

private def parity : Parity := ⟨Loop.Even,Loop.constant,Loop.odd,Loop.homotopy⟩

variable {F : Point → ℂ} (c : ContinuousOn F box)
    (fold : ∀ x y : ℝ, max |x| |y| = 1 → F (x,y) = F (x,-y))
    (inj : InjOn F core)

include c fold inj in
theorem retrace : Loop.Even (fun t => F (path t) - F 0) := by
  let u (t : ℝ) := min t (2-t)
  have range (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) : u t ∈ Icc (0:ℝ) 1 := by
    refine ⟨le_min ht.1 (by linarith [ht.2]),min_le_iff.mpr ?_⟩
    by_cases h : t ≤ 1
    · exact Or.inl h
    exact Or.inr (by linarith)
  have eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) : F (path (u t)) = F (path t) := by
    rcases le_total t 1 with h|h
    · rw [show u t = t from min_eq_left (by linarith)]
    have k : 2-t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith⟩
    have e := flip k
    rw [sub_sub_cancel] at e
    rw [show u t = 2-t from min_eq_right (by linarith)]
    exact (fold _ _ (boundary (t := 2-t) ⟨k.1,by linarith [k.2]⟩)).trans (congrArg F e.symm)
  let H (s t : ℝ) := F (path (s * u t)) - F 0
  have time {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 2) :
      s*u t ∈ Icc (0:ℝ) 2 := by
    have a := range _ ht
    exact ⟨mul_nonneg hs.1 a.1,(mul_le_of_le_one_left a.1 hs.2).trans
      (a.2.trans (by norm_num))⟩
  have pc : Continuous (fun z : Point => path (z.1 * u z.2)) :=
    continuous_path.comp (by unfold u; fun_prop)
  have smooth : ContinuousOn (Function.uncurry H) Tube :=
    (c.comp pc.continuousOn (fun _ h => rim_mem (time h.1 h.2))).sub continuousOn_const
  have h := Loop.homotopy H smooth (fun _ hs _ ht =>
    sub_ne_zero.mpr (avoid parity c inj (rim (time hs ht))))
    (fun s _ => by norm_num [H,u]) (by simpa only [H,zero_mul] using Loop.constant (F (path 0)-F 0))
  obtain ⟨v,hv,e,root⟩ := h
  refine ⟨v,hv,e,fun t ht => ?_⟩
  rw [root t ht]
  unfold H
  rw [one_mul,eq t ht]

theorem obstruction (F : Point → ℂ) (c : ContinuousOn F box)
    (fold : ∀ x y : ℝ, max |x| |y| = 1 → F (x,y) = F (x,-y)) : ¬ InjOn F core := by
  intro inj
  let H (s t : ℝ) := F ((1-s/2) • path t) - F 0
  have smooth : ContinuousOn (Function.uncurry H) Tube := by
    have pc : Continuous (fun z : Point => (1-z.1/2) • path z.2) :=
      (continuous_const.sub (continuous_fst.div_const 2)).smul (continuous_path.comp continuous_snd)
    refine (c.comp pc.continuousOn ?_).sub continuousOn_const
    intro z h
    exact outside (rim h.2) (by linarith [h.1.2]) (by linarith [h.1.1])
  have nz (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) : H s t ≠ 0 := by
    apply sub_ne_zero.mpr
    rcases hs.1.eq_or_lt with e|l
    · subst s
      rw [zero_div,sub_zero,one_smul]
      exact avoid parity c inj (rim ht)
    apply inj.ne (inside (rim ht) (by linarith [hs.2]) (by linarith)) center
    simpa only [zero_smul] using different (rim ht) (by linarith [hs.2] : 1-s/2 ≠ 0)
  apply turn parity c inj
  have big : Loop.Even (H 0) := by
    simpa only [H,zero_div,sub_zero,one_smul] using retrace c fold inj
  have h := Loop.homotopy H smooth nz (by intro s _; unfold H; rw [closed]) big
  simpa only [H,show (1:ℝ)-1/2 = 1/2 by norm_num,small] using h

assert_kernel_only retrace
assert_kernel_only obstruction
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square
