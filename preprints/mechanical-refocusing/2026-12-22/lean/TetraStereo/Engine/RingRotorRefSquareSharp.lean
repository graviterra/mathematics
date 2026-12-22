import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSquareTimes
import Mathlib.NumberTheory.Real.Irrational

/-!
# An exact identification criterion on the one-edge example

The harmonic square with weights (1/2,12,1/2,12) has another labelled
realization on every schedule in πℤ. A single time outside that grid
determines every edge law, even against arbitrary conservative competitors
on the same labelled cycle with zero edge force at zero displacement.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square

open Real
open scoped InnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {L M : Set ℝ} {t : ℝ} {V : Positions 4 Y → ℝ} {f g : ZMod 4 → Y → Y}

abbrev unitEdge (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :=
  edge Y (scale (fun _ : ZMod 4 => 1))

/-- The other two positive frequencies cannot both resonate away from zero. -/
theorem separate (ht : t ≠ 0) : sin (5*t) ≠ 0 ∨ sin (√24*t) ≠ 0 := by
  by_contra! h
  obtain ⟨m,hm⟩ := sin_eq_zero_iff.mp h.1
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp h.2
  have hm' : (m:ℝ) ≠ 0 := fun e => (mul_ne_zero (by norm_num) ht : (5:ℝ)*t ≠ 0)
    (by rw [← hm,e,zero_mul])
  have irr : Irrational (√24) := by
    rw [irrational_sqrt_ofNat_iff]
    rintro ⟨j,hj⟩
    rcases le_or_gt j 4 with le|gt
    · have := Nat.mul_le_mul le le
      omega
    · have := Nat.mul_le_mul gt gt
      omega
  apply irr.ne_rational (5*n) m
  rw [eq_div_iff hm']
  push_cast
  apply mul_right_cancel₀ pi_ne_zero
  rw [mul_assoc,hm,mul_assoc,hn]
  ring

private theorem recover {a i : ZMod 4} (hi : i ≠ a) {s : ℝ} (hs : s ≠ 0)
    (hg : ∀ j, g j 0 = 0) (R : Y → Site Y)
    (zero : ∀ y x, R y (assembled (unitEdge Y) g x) = 0)
    (anchor : ∀ y z, R y ((unitEdge Y a).adjoint (g a z)) = 0)
    (signal : ∀ y z, R y ((unitEdge Y i).adjoint z) = s * ⟪y,z⟫_ℝ) :
    ∀ z, g i z = 0 := by
  intro z
  obtain ⟨x,r⟩ := (of_mass Y (n := 4) le_rfl (m := fun _ => 1) (fun _ => one_pos) a).release i hi z
  apply ext_inner_left ℝ
  intro y
  have e := zero y x
  rw [r.sum_pair hi g hg,map_add,anchor,signal,add_zero] at e
  rw [inner_zero_right]
  exact (mul_eq_zero.mp e).resolve_left hs

private theorem read_edges (hg : ∀ j, g j 0 = 0)
    (one : ∀ y x, oddMode y 1 (-1) (assembled (unitEdge Y) g x) = 0)
    (other : (∀ y x, oddMode y 1 1 (assembled (unitEdge Y) g x) = 0) ∨
      (∀ y x, evenMode y (assembled (unitEdge Y) g x) = 0)) : ∀ i z, g i z = 0 := by
  have blind (y z : Y) : oddMode y 1 (-1) ((unitEdge Y 1).adjoint z) = 0 := by
    simp (config := { decide := true }) [oddMode,coord_apply,unitEdge,adjoint_apply,scale]
  have h0 : ∀ z, g 0 z = 0 := by
    apply recover (a := 1) (by decide) (s := 2) (by norm_num) hg _ one (fun y z => blind y _)
    intro y z
    simp (config := { decide := true }) [oddMode,coord_apply,unitEdge,adjoint_apply,scale]
    ring
  have h2 : ∀ z, g 2 z = 0 := by
    apply recover (a := 1) (by decide) (s := -2) (by norm_num) hg _ one (fun y z => blind y _)
    intro y z
    simp (config := { decide := true }) [oddMode,coord_apply,unitEdge,adjoint_apply,scale]
    ring
  have clear (R : Y → Site Y) (y z : Y) : R y ((unitEdge Y 0).adjoint (g 0 z)) = 0 := by
    rw [h0,map_zero,map_zero]
  intro i
  have all : ∀ j : ZMod 4, j = 0 ∨ j = 2 ∨ j = 1 ∨ j = 3 := by decide
  rcases all i with rfl|rfl|rfl|rfl
  · exact h0
  · exact h2
  · rcases other with h|h
    · apply recover (a := 0) (by decide) (s := -2) (by norm_num) hg _ h (clear _)
      intro y z
      simp (config := { decide := true }) [oddMode,coord_apply,unitEdge,adjoint_apply,scale]
      ring
    · apply recover (a := 0) (by decide) (s := 2) (by norm_num) hg _ h (clear _)
      intro y z
      simp (config := { decide := true }) [evenMode,coord_apply,unitEdge,adjoint_apply,scale]
      ring
  · rcases other with h|h
    · apply recover (a := 0) (by decide) (s := -2) (by norm_num) hg _ h (clear _)
      intro y z
      simp (config := { decide := true }) [oddMode,coord_apply,unitEdge,adjoint_apply,scale]
      ring
    · apply recover (a := 0) (by decide) (s := -2) (by norm_num) hg _ h (clear _)
      intro y z
      simp (config := { decide := true }) [evenMode,coord_apply,unitEdge,adjoint_apply,scale]
      ring

theorem identify (ht : t ∈ L) (hs : sin t ≠ 0) (hz : ∀ i, f i 0 = 0)
    (hw : Work (assembled (unitEdge Y) f) V)
    (he : observation (field original) L = observation (assembled (unitEdge Y) f) M) :
    ∀ i, (bonds original i).pull = f i := by
  let g := fun i y => (bonds original i).pull y - f i y
  have hg (i : ZMod 4) : g i 0 = 0 := by simp [g,hz,Stretch.pull_zero]
  have test (R : Site Y) {k : ℝ} (hk : k ≠ 0)
      (hr : Carries original R (-(k^2))) (hn : sin (k*t) ≠ 0) (x : Positions 4 Y) :
      R (assembled (unitEdge Y) g x) = 0 := by
    have h : R (field original x) = R (assembled (unitEdge Y) f x) := by
      by_contra ne
      exact hn (mode_zero hk hr x ne hw he t ht)
    have diff : assembled (unitEdge Y) g x = field original x - assembled (unitEdge Y) f x := by
      simp only [g,field,unitEdge,Stretch.force,assembled,map_sub,Finset.sum_sub_distrib]
    rw [diff,map_sub,h,sub_self]
  have one (y : Y) : Carries original (oddMode y 1 (-1)) (-((1:ℝ)^2)) :=
    odd_carries y (by norm_num [original]) (by norm_num [original])
  have all : ∀ i z, g i z = 0 := by
    apply read_edges hg (fun y => test _ one_ne_zero (one y) (by simpa using hs))
    rcases separate (t := t) (by intro h; exact hs (by rw [h,sin_zero])) with h|h
    · left
      intro y
      apply test _ (k := 5) (by norm_num) _ h
      exact odd_carries y (by norm_num [original]) (by norm_num [original])
    · right
      intro y
      apply test _ (k := √24) (by positivity) _ h
      intro x
      rw [even_force,sq_sqrt (by norm_num)]
      norm_num [original]
  exact fun i => funext fun z => sub_eq_zero.mp (all i z)

/-- The reference is fixed. The rival's edge functions, potential and
schedule are all quantified independently. -/
theorem sharp [Nontrivial Y] :
    (∀ (f : ZMod 4 → Y → Y) (V : Positions 4 Y → ℝ) (M : Set ℝ),
      (∀ i, f i 0 = 0) → Work (assembled (unitEdge Y) f) V →
      observation (field original) L = observation (assembled (unitEdge Y) f) M →
      ∀ i, (bonds original i).pull = f i) ↔ ∃ t ∈ L, sin t ≠ 0 := by
  constructor
  · intro unique
    by_contra! h
    have he := (single_iff (Y := Y) (L := L)).mpr fun t ht => sin_eq_zero_iff.mp (h t ht)
    have bad := unique (fun i => (bonds changed i).pull) _ L (fun _ => Stretch.pull_zero _)
      (Stretch.split _ (bonds changed)).work he 0
    exact (one_edge (Y := Y)).2.2.2.1 bad
  · rintro ⟨t,ht,hs⟩ f V M hz hw he
    exact identify ht hs hz hw he

assert_kernel_only separate
assert_kernel_only read_edges
assert_kernel_only identify
assert_kernel_only sharp

end TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square
end
