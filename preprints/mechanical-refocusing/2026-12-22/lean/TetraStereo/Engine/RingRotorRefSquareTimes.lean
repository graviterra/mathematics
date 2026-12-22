import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSquare

/-!
# Exact times of ambiguity for the harmonic square

A discrepancy visible in a scalar mode can survive only at its half-periods.
For the original square, even a competitor with a different schedule
cannot change the first stiffness if any reference lag is outside πℤ.
Conversely the displayed one-edge replacement agrees on every shared
schedule in πℤ. The same set of times works for the ninefold example.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square

open Real Refocus Census
open scoped InnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {p q : Weights} {L M : Set ℝ} {k : ℝ}

theorem all_multiples (h : (complete (Y := Y) p).atTime π = (complete q).atTime π)
    (hs : ∀ t ∈ L, ∃ n : ℤ, n*π = t) :
    (∀ t ∈ L, (complete (Y := Y) p).atTime t = (complete q).atTime t) ∧
    travel (field (Y := Y) p) L = travel (field q) L ∧
    observation (field (Y := Y) p) L = observation (field q) L := by
  have e (t : ℝ) (ht : t ∈ L) :
      (complete (Y := Y) p).atTime t = (complete q).atTime t := by
    apply generated_phase _ _ (regular p) (regular q) (L := {π}) (by simpa using h)
    apply subset_closure
    obtain ⟨n,rfl⟩ := hs t ht
    simpa only [zsmul_eq_mul] using (AddSubgroup.closure ({π} : Set ℝ)).zsmul_mem
      (AddSubgroup.subset_closure (Set.mem_singleton π)) n
  have ht := phase_travel _ _ (regular p) (regular q) e
  exact ⟨e,ht,by unfold observation; rw [ht]⟩

private theorem harmonic (p : Weights) : field (Y := Y) p =
    Stretch.stiffness (edge Y (scale (fun _ => 1))) (bonds p) := by
  funext x
  unfold field Stretch.force Stretch.stiffness
  rw [linearBonds_apply]
  refine congrArg (fun f : ZMod 4 → Y → Y =>
    assembled (edge Y (scale (fun _ : ZMod 4 => 1))) f x) ?_
  funext i y
  simp only [Stretch.pull,bonds,mul_zero,zero_div,zero_smul,add_zero]

/-- The hidden kick must return to zero in every measured oscillator. -/
theorem mode_zero {G : Positions 4 Y → Positions 4 Y} {V : Positions 4 Y → ℝ}
    {R : Site Y} (hk : k ≠ 0) (hr : Square.Carries p R (-(k^2))) (x : Positions 4 Y)
    (hne : R (field p x) ≠ R (G x)) (hg : Work G V)
    (he : observation (field p) L = observation G M) :
    ∀ t ∈ L, sin (k*t) = 0 := by
  obtain ⟨r,v,hx,hv,hm,hz⟩ := (Stretch.split _ (bonds p)).hidden hg he x
  rw [← harmonic] at hm
  have s := hr.project hm
  intro t ht
  have e := (Spring.complete hk).actual (Spring.smooth k) s |t|
  rw [← Complete.atTime,Spring.phase hk] at e
  have pos := congrArg Prod.fst e
  change Spring.position k (R (r 0)) (R (v 0)) |t| = R (r |t|) at pos
  rw [hx,hv,(hz t (subset_closure ht)).1,Spring.position,map_zero,map_sub,zero_mul,
    zero_add] at pos
  have h := (mul_eq_zero.mp pos).resolve_left (div_ne_zero (sub_ne_zero.mpr hne) hk)
  rcases le_total 0 t with ht' | ht'
  · rwa [abs_of_nonneg ht'] at h
  · simpa only [abs_of_nonpos ht',mul_neg,sin_neg,neg_eq_zero] using h

variable [Nontrivial Y]

theorem odd_zero (w : ℝ) (hk : k ≠ 0)
    (hu : 2*p.a+p.b + p.b*w = k^2) (hv : p.b + (2*p.c+p.b)*w = k^2*w)
    (hne : 2*p.a+p.b + p.b*w ≠ 2*q.a+q.b + q.b*w)
    (he : observation (field (Y := Y) p) L = observation (field q) M) :
    ∀ t ∈ L, sin (k*t) = 0 := by
  obtain ⟨y,hy⟩ := exists_ne (0:Y)
  let x : Positions 4 Y := WithLp.toLp 2 fun i => if i = 1 then y else 0
  have r : Square.Carries p (oddMode y 1 w) (-(k^2)) :=
    odd_carries y (by simpa only [mul_one] using hu) (by simpa only [mul_one] using hv)
  have f (a : Weights) : oddMode y 1 w (field a x) =
      (2*a.a+a.b+a.b*w) * ⟪y,y⟫_ℝ := by
    rw [odd_force]
    simp [oddMode,coord_apply,x,show (0:ZMod 4) ≠ 1 by decide,
      show (2:ZMod 4) ≠ 1 by decide,show (3:ZMod 4) ≠ 1 by decide]
  apply mode_zero (G := field q) hk r x _ (Stretch.split _ (bonds q)).work he
  rw [f,f]
  exact fun eq => hne (mul_right_cancel₀ (inner_self_ne_zero.mpr hy) eq)

/-- The other three stiffnesses and even the competitor's schedule may be unknown. -/
theorem first_fixed (he : observation (field (Y := Y) original) L = observation (field q) M)
    {t : ℝ} (ht : t ∈ L) (hs : sin t ≠ 0) : original.a = q.a := by
  by_contra ne
  have h := odd_zero (-1) (k := 1) one_ne_zero (by norm_num [original])
    (by norm_num [original]) (by intro h; apply ne; linarith only [h]) he t ht
  exact hs (by simpa using h)

theorem single_iff :
    observation (field (Y := Y) original) L = observation (field changed) L ↔
      ∀ t ∈ L, ∃ n : ℤ, n*π = t := by
  refine ⟨fun he t ht => sin_eq_zero_iff.mp ?_,
    fun hs => (all_multiples single_phase hs).2.2⟩
  by_contra hn
  have e := first_fixed he ht hn
  norm_num [original,changed] at e

theorem ninefold_iff :
    observation (field (Y := Y) pythagorean) L = observation (field ninefold) L ↔
      ∀ t ∈ L, ∃ n : ℤ, n*π = t := by
  refine ⟨fun he t ht => ?_,fun hs => (all_multiples ninefold_phase hs).2.2⟩
  obtain ⟨m,hm⟩ := sin_eq_zero_iff.mp (odd_zero (-1) (k := 3) (by norm_num)
    (by norm_num [pythagorean]) (by norm_num [pythagorean])
    (by norm_num [pythagorean,ninefold]) he t ht)
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp (odd_zero 1 (k := 5) (by norm_num)
    (by norm_num [pythagorean]) (by norm_num [pythagorean])
    (by norm_num [pythagorean,ninefold]) he t ht)
  refine ⟨2*m-n,?_⟩
  push_cast
  linear_combination 2*hm - hn

assert_kernel_only all_multiples
assert_kernel_only mode_zero
assert_kernel_only odd_zero
assert_kernel_only first_fixed
assert_kernel_only single_iff
assert_kernel_only ninefold_iff

end TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square
end
